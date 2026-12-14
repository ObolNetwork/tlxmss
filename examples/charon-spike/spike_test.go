// Copyright © 2026 Obol Labs Inc. SPDX-License-Identifier: MIT OR Apache-2.0

//go:build pqspike

package pqspike

import (
	"context"
	"crypto/sha256"
	"encoding/binary"
	"fmt"
	"maps"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"github.com/stretchr/testify/require"

	"github.com/obolnetwork/charon/core/qbft"
)

const password = "pqspike"

// shape is a t-of-n key of testdata.
type shape struct {
	t, n int
	dir  string
}

func (s shape) String() string { return fmt.Sprintf("%dof%d", s.t, s.n) }

var (
	shape2of3 = shape{t: 2, n: 3, dir: "testdata"}
	shape3of4 = shape{t: 3, n: 4, dir: filepath.Join("testdata", "3of4")}
	shapes    = []shape{shape2of3, shape3of4}
)

// openSigners opens the operators' key shares of a shape, with leaf records under recordsDir/records-<i>.
func openSigners(t *testing.T, sh shape, recordsDir string) []*Signer {
	t.Helper()

	var signers []*Signer

	for i := range sh.n {
		records := filepath.Join(recordsDir, fmt.Sprintf("records-%d", i))

		mode := uint32(OpenResume)
		if _, err := os.Stat(records); os.IsNotExist(err) {
			mode = OpenProvision
		}

		s, err := OpenSigner(
			filepath.Join(sh.dir, fmt.Sprintf("keystore-%d.json", i)),
			[]byte(password),
			filepath.Join(sh.dir, "cache.ssz"),
			records,
			mode,
		)
		require.NoError(t, err)
		require.Equal(t, i, s.ID)
		require.Equal(t, sh.t, s.Threshold)
		require.Equal(t, sh.n, s.Operators)
		require.Equal(t, 16, s.Leaves)

		signers = append(signers, s)
	}

	t.Cleanup(func() {
		for _, s := range signers {
			if s.h != nil {
				s.Close()
			}
		}
	})

	return signers
}

// rootFor is a signing root of 32 bytes and the 4 zero bytes that pad it to the 36 bytes that leanXMSS signs.
func rootFor(instance int64, salt string) [RootSize]byte {
	var b [8]byte
	binary.LittleEndian.PutUint64(b[:], uint64(instance))

	var root [RootSize]byte
	digest := sha256.Sum256(append([]byte(salt), b[:]...))
	copy(root[:], digest[:])

	return root
}

func same(p Proposal, n int) []Proposal {
	resp := make([]Proposal, n)
	for i := range resp {
		resp[i] = p
	}

	return resp
}

// requireSigned asserts that each node has the same signature of p and that it verifies.
func requireSigned(t *testing.T, signers []*Signer, p Proposal, results []Result) {
	t.Helper()

	nodes := make([]int, len(results))
	for i := range nodes {
		nodes[i] = i
	}

	requireSignedBy(t, signers, p, results, nodes)
}

// requireSignedBy asserts that the given nodes have the same signature of p and that it verifies.
func requireSignedBy(t *testing.T, signers []*Signer, p Proposal, results []Result, nodes []int) {
	t.Helper()

	for _, i := range nodes {
		res := results[i]
		require.NoError(t, res.Err, "node %d", i)
		require.Equal(t, p, res.Value, "node %d", i)
		require.Equal(t, results[nodes[0]].Signature, res.Signature, "node %d", i)
	}

	sig := results[nodes[0]].Signature
	require.Len(t, sig, SignatureSize)
	require.Equal(t, p.Leaf, binary.LittleEndian.Uint32(sig[:4]))
	require.True(t, Verify(signers[0].PublicKey, p.Root, sig[:]))
	require.False(t, Verify(signers[0].PublicKey, [RootSize]byte{1}, sig[:]))
}

// shareAudit checks every broadcast message for round-1 shares outside COMMITs and counts what it saw.
type shareAudit struct {
	mu              sync.Mutex
	violations      []error
	commitsShares   int
	commitsNoShares int
	decidedNested   int
	roundChanges    int
	justifiedRC     int
}

func (a *shareAudit) observe(m Msg) {
	a.mu.Lock()
	defer a.mu.Unlock()

	if err := CheckShares(m); err != nil {
		a.violations = append(a.violations, err)
	}

	switch m.Type() {
	case qbft.MsgCommit:
		if len(m.Round1) > 0 {
			a.commitsShares++
		} else {
			a.commitsNoShares++
		}
	case qbft.MsgDecided:
		for _, j := range m.Justification() {
			if len(j.(Msg).Round1) > 0 {
				a.decidedNested++
			}
		}
	case qbft.MsgRoundChange:
		a.roundChanges++
		if len(m.Justification()) > 0 {
			a.justifiedRC++
		}
	default:
	}
}

func config(signers []*Signer, mode Mode, delay time.Duration) Config {
	return Config{
		Signers:      signers,
		Delay:        delay,
		RoundTimeout: 300 * time.Millisecond,
		Mode:         mode,
	}
}

// TestHappyPath signs several leaves with QBFT and commit-piggybacked round-1 shares, and with the baseline, at each
// shape.
func TestHappyPath(t *testing.T) {
	for _, sh := range shapes {
		t.Run(sh.String(), func(t *testing.T) {
			signers := openSigners(t, sh, t.TempDir())
			ctx := context.Background()

			for _, mode := range []Mode{ModePiggyback, ModeTwoRound} {
				audit := new(shareAudit)
				cfg := config(signers, mode, 2*time.Millisecond)
				cfg.OnBroadcast = audit.observe

				quorums := make(map[uint32]bool)

				for k := range 6 {
					leaf := uint32(k)
					if mode == ModeTwoRound {
						leaf += 8
					}

					instance := int64(leaf) + 1000
					p := Proposal{Root: rootFor(instance, "happy"), Leaf: leaf}

					results := RunDuty(ctx, cfg, instance, same(p, sh.n))
					requireSigned(t, signers, p, results)

					for _, res := range results {
						require.False(t, res.Fallback)
						require.Equal(t, results[0].Rho, res.Rho)
						quorums[res.Quorum1] = true
					}
				}

				require.Empty(t, audit.violations)

				if mode == ModePiggyback {
					require.Positive(t, audit.commitsShares)
					require.Zero(t, audit.commitsNoShares)
				} else {
					require.Zero(t, audit.commitsShares)
				}

				t.Logf("%v: round-1 quorums used %v", mode, slices.Sorted(maps.Keys(quorums)))
			}
		})
	}
}

// TestSameSignatureForEveryQuorum asserts that every quorum J gives rho and the same signature, with each J's
// round-1 shares and round-2 shares, also when a node outside J combines: through the steps, and through QBFT duties
// that sign the same root at one leaf with each node crashed in turn, so that the decided COMMITs cover each J.
func TestSameSignatureForEveryQuorum(t *testing.T) {
	for _, sh := range shapes {
		t.Run(sh.String(), func(t *testing.T) {
			signers := openSigners(t, sh, t.TempDir())

			const leaf = 11

			root := rootFor(leaf, "every-quorum")

			var sigs [][SignatureSize]byte

			for _, set := range Quorums(sh.n, sh.t) {
				quorum := Members(set)
				// The lowest operator outside J combines (J is never everyone here, since t < n).
				outside := -1
				for k := range sh.n {
					if !slices.Contains(quorum, k) {
						outside = k

						break
					}
				}
				require.NotEqual(t, -1, outside, "J must leave an operator outside it")
				require.NotContains(t, quorum, outside)
				combiner := signers[outside]

				var r1 [][ValueSize]byte

				for _, j := range quorum {
					share, err := signers[j].Round1Share(leaf, quorum, Round1Context(7, 1))
					require.NoError(t, err)

					r1 = append(r1, share)
				}

				rho, err := combiner.CombineRound1(leaf, quorum, r1)
				require.NoError(t, err)

				var r2 [][]byte

				for _, j := range quorum {
					share, err := signers[j].Round2Shares(leaf, root, quorum, rho)
					require.NoError(t, err)

					r2 = append(r2, share)
				}

				sig, err := combiner.CombineRound2(leaf, root, quorum, rho, r2)
				require.NoError(t, err)
				require.True(t, Verify(signers[0].PublicKey, root, sig[:]))

				sigs = append(sigs, sig)
			}

			for _, sig := range sigs {
				require.Equal(t, sigs[0], sig)
			}

			// Through QBFT: crash each node in turn at the same leaf and root, so each J is the decided one.
			p := Proposal{Root: root, Leaf: leaf}

			for crashed := range sh.n {
				cfg := config(signers, ModePiggyback, 2*time.Millisecond)
				cfg.Crashed = map[int]bool{crashed: true}

				// The leader of round 1 is never the crashed node, so each duty decides in round 1.
				instance := int64(6000 + 10*crashed)
				for (instance+1)%int64(sh.n) == int64(crashed) {
					instance++
				}

				tctx, cancel := context.WithTimeout(context.Background(), 20*time.Second)
				results := RunDuty(tctx, cfg, instance, same(p, sh.n))

				cancel()

				live := liveNodes(sh.n, crashed)
				requireSignedBy(t, signers, p, results, live)
				require.Equal(t, sigs[0], results[live[0]].Signature)

				for _, i := range live {
					require.Equal(t, maskOf(live), results[i].Quorum1, "node %d", i)
					require.Equal(t, maskOf(live), results[i].Quorum2, "node %d", i)
				}
			}
		})
	}
}

// liveNodes returns the nodes 0..n-1 but the crashed ones.
func liveNodes(n int, crashed ...int) []int {
	var resp []int

	for i := range n {
		if !slices.Contains(crashed, i) {
			resp = append(resp, i)
		}
	}

	return resp
}

func maskOf(nodes []int) uint32 {
	var resp uint32
	for _, i := range nodes {
		resp |= 1 << i
	}

	return resp
}

// TestSharesOnlyOnCommit asserts that no round-1 share is ever on a non-COMMIT message, through a round change with a
// prepared value and through a lagging node that decides from a DECIDED message.
func TestSharesOnlyOnCommit(t *testing.T) {
	tests := []struct {
		name  string
		leaf  uint32
		drop  func(from, to int, m Msg) bool
		check func(t *testing.T, a *shareAudit, results []Result)
	}{
		{
			name: "commits_lost_in_round_1",
			leaf: 4,
			// Every node prepares in round 1 but no COMMIT reaches a peer, so round 2 starts from ROUND-CHANGEs
			// that carry the prepared certificate; the round-1 COMMIT shares (context of round 1) never combine with
			// those of round 2.
			drop: func(from, to int, m Msg) bool {
				return from != to && m.Type() == qbft.MsgCommit && m.Round() == 1
			},
			check: func(t *testing.T, a *shareAudit, results []Result) {
				t.Helper()
				require.Positive(t, a.justifiedRC)

				for _, res := range results {
					require.GreaterOrEqual(t, res.DecidedRound, int64(2))
				}
			},
		},
		{
			name: "node_0_isolated_in_round_1",
			leaf: 5,
			// Node 2 leads round 1 of this instance (2005 + 1 = 2 mod 3 and mod 4). The other nodes decide in round
			// 1 without node 0, which then times out, and decides from the DECIDED message that answers its
			// ROUND-CHANGE, with the shares on the nested COMMITs.
			drop: func(from, to int, m Msg) bool {
				return from != to && (from == 0 || to == 0) && m.Round() == 1 && m.Type() != qbft.MsgDecided
			},
			check: func(t *testing.T, a *shareAudit, results []Result) {
				t.Helper()
				require.Positive(t, a.decidedNested)
				require.Positive(t, a.roundChanges)
			},
		},
		{
			name: "leader_of_round_1_silent",
			leaf: 6,
			// The PRE-PREPARE of round 1 is lost, so no node prepares or commits in round 1.
			drop: func(from, to int, m Msg) bool {
				return from != to && m.Type() == qbft.MsgPrePrepare && m.Round() == 1
			},
			check: func(t *testing.T, a *shareAudit, results []Result) {
				t.Helper()
				require.Positive(t, a.roundChanges)

				for _, res := range results {
					require.GreaterOrEqual(t, res.DecidedRound, int64(2))
				}
			},
		},
	}

	for _, sh := range shapes {
		signers := openSigners(t, sh, t.TempDir())

		for _, test := range tests {
			t.Run(sh.String()+"/"+test.name, func(t *testing.T) {
				audit := new(shareAudit)
				cfg := config(signers, ModePiggyback, 2*time.Millisecond)
				cfg.OnBroadcast = audit.observe
				cfg.Drop = test.drop

				instance := int64(test.leaf) + 2000
				p := Proposal{Root: rootFor(instance, test.name), Leaf: test.leaf}

				tctx, cancel := context.WithTimeout(context.Background(), 20*time.Second)
				defer cancel()

				results := RunDuty(tctx, cfg, instance, same(p, sh.n))
				requireSigned(t, signers, p, results)
				require.Empty(t, audit.violations)
				require.Positive(t, audit.commitsShares)
				test.check(t, audit, results)
			})
		}
	}

	// The checker itself flags a share on another message type, or a COMMIT with shares nested in a ROUND-CHANGE.
	share := map[uint32][ValueSize]byte{3: {1}}
	require.Error(t, CheckShares(Msg{typ: qbft.MsgPrepare, Round1: share}))
	require.Error(t, CheckShares(Msg{typ: qbft.MsgRoundChange, just: []qbft.Msg[int64, Proposal, Proposal]{Msg{typ: qbft.MsgCommit, Round1: share}}}))
	require.NoError(t, CheckShares(Msg{typ: qbft.MsgDecided, just: []qbft.Msg[int64, Proposal, Proposal]{Msg{typ: qbft.MsgCommit, Round1: share}}}))
}

// TestRefuseOtherRoot asserts that a node that signed leaf e with root A refuses root B at e, also after it reopens
// its key share on the same records.
func TestRefuseOtherRoot(t *testing.T) {
	for _, sh := range shapes {
		t.Run(sh.String(), func(t *testing.T) {
			dir := t.TempDir()
			signers := openSigners(t, sh, dir)
			ctx := context.Background()
			cfg := config(signers, ModePiggyback, 2*time.Millisecond)

			const leaf = 3

			a := Proposal{Root: rootFor(1, "A"), Leaf: leaf}
			b := Proposal{Root: rootFor(2, "B"), Leaf: leaf}

			requireSigned(t, signers, a, RunDuty(ctx, cfg, 3001, same(a, sh.n)))

			// A second duty that QBFT decides with another root at the same leaf: every node refuses round 2.
			tctx, cancel := context.WithTimeout(ctx, 5*time.Second)
			defer cancel()

			for i, res := range RunDuty(tctx, cfg, 3002, same(b, sh.n)) {
				require.ErrorIs(t, res.Err, ErrRefused, "node %d", i)
				require.Contains(t, res.Err.Error(), fmt.Sprintf("leaf %d holds another root", leaf))
			}

			// Reopen the key shares on the same records; round 2 for B is still refused, for A still served.
			for _, s := range signers {
				s.Close()
			}

			signers = openSigners(t, sh, dir)
			quorum := liveNodes(sh.t)
			combiner := signers[sh.n-1]

			var shares [][ValueSize]byte

			for _, j := range quorum {
				share, err := signers[j].Round1Share(leaf, quorum, Round1Context(9, 1))
				require.NoError(t, err)

				shares = append(shares, share)
			}

			rho, err := combiner.CombineRound1(leaf, quorum, shares)
			require.NoError(t, err)

			for _, j := range quorum {
				_, err := signers[j].Round2Shares(leaf, b.Root, quorum, rho)
				require.ErrorIs(t, err, ErrRefused)

				_, err = signers[j].Round2Shares(leaf, a.Root, quorum, rho)
				require.NoError(t, err)
			}

			// Shares of two contexts do not combine.
			other, err := signers[1].Round1Share(leaf, quorum, Round1Context(9, 2))
			require.NoError(t, err)

			mixed := slices.Clone(shares)
			mixed[1] = other
			_, err = combiner.CombineRound1(leaf, quorum, mixed)
			require.ErrorContains(t, err, "does not match its commitment")
		})
	}
}

// TestLatency measures the per-duty latency of the commit-piggybacked flow against the two-round baseline, with an
// emulated one-way message delay, at each shape.
func TestLatency(t *testing.T) {
	if testing.Short() {
		t.Skip("slow")
	}

	const duties = 12 // Plus one warm-up duty at leaf 15.

	ctx := context.Background()

	var (
		report strings.Builder
		cases  atomic.Int32
	)

	fmt.Fprintf(&report, "\n| shape | one-way delay | flow | QBFT decide (median) | decide to signature (median) | signature at all nodes (median) | min | max | Rust step time per duty, all nodes |\n")
	fmt.Fprintf(&report, "|---|---|---|---|---|---|---|---|---|\n")

	for _, sh := range shapes {
		for _, delay := range []time.Duration{17500 * time.Microsecond, 35 * time.Millisecond} {
			for _, mode := range []Mode{ModePiggyback, ModeTwoRound} {
				signers := openSigners(t, sh, t.TempDir())
				cfg := config(signers, mode, delay)
				cfg.RoundTimeout = 2 * time.Second

				var decided, post, all []time.Duration

				warm := Proposal{Root: rootFor(4999, "warm-up"), Leaf: 15}
				requireSigned(t, signers, warm, RunDuty(ctx, cfg, 4999, same(warm, sh.n)))

				_ = CgoTime()

				for k := range duties {
					instance := int64(k) + 4000
					p := Proposal{Root: rootFor(instance, "latency"), Leaf: uint32(k)}
					results := RunDuty(ctx, cfg, instance, same(p, sh.n))
					requireSigned(t, signers, p, results)

					var dec, last, tail time.Duration
					for _, res := range results {
						dec = max(dec, res.Decided)
						last = max(last, res.Elapsed)
						tail = max(tail, res.Elapsed-res.Decided)
						require.Equal(t, int64(1), res.DecidedRound)
						require.False(t, res.Fallback)
					}

					decided = append(decided, dec)
					post = append(post, tail)
					all = append(all, last)
				}

				cgo := CgoTime() / duties

				slices.Sort(decided)
				slices.Sort(post)
				slices.Sort(all)
				fmt.Fprintf(&report, "| %v | %v | %v | %v | %v | %v | %v | %v | %v |\n", sh, delay, mode,
					decided[duties/2].Round(100*time.Microsecond), post[duties/2].Round(100*time.Microsecond),
					all[duties/2].Round(100*time.Microsecond),
					all[0].Round(100*time.Microsecond), all[duties-1].Round(100*time.Microsecond), cgo.Round(10*time.Microsecond))
				cases.Add(1)
			}
		}
	}

	require.Equal(t, int32(8), cases.Load())
	t.Log(report.String())
}

// TestStepCosts logs the time of each Rust step for one signing at each shape, run sequentially on one goroutine.
func TestStepCosts(t *testing.T) {
	for _, sh := range shapes {
		signers := openSigners(t, sh, t.TempDir())
		quorum := liveNodes(sh.t)
		outside := signers[sh.n-1]

		for _, leaf := range []uint32{12, 13, 14} {
			root := rootFor(int64(leaf), "costs")
			ctx := Round1Context(int64(leaf), 1)

			t0 := time.Now()

			var r1 [][ValueSize]byte

			for _, j := range quorum {
				share, err := signers[j].Round1Share(leaf, quorum, ctx)
				require.NoError(t, err)

				r1 = append(r1, share)
			}

			t1 := time.Now()
			rho, err := outside.CombineRound1(leaf, quorum, r1)
			require.NoError(t, err)

			t2 := time.Now()
			first, err := signers[0].Round2Shares(leaf, root, quorum, rho) // Includes the randomizer grind.
			require.NoError(t, err)

			t3 := time.Now()
			r2 := [][]byte{first}

			for _, j := range quorum[1:] {
				share, err := signers[j].Round2Shares(leaf, root, quorum, rho)
				require.NoError(t, err)

				r2 = append(r2, share)
			}

			t4 := time.Now()
			sig, err := outside.CombineRound2(leaf, root, quorum, rho, r2) // Grinds too: no cache outside J.
			require.NoError(t, err)

			t5 := time.Now()
			sig2, err := signers[0].CombineRound2(leaf, root, quorum, rho, r2) // Cached grind.
			require.NoError(t, err)
			require.Equal(t, sig, sig2)

			t6 := time.Now()

			t.Logf("%v leaf %d: round1 share %v, combine1 %v, round2 share (grind+record+eval) %v, round2 share (other node) %v, combine2 (grind+verify) %v, combine2 (cached grind) %v, round-2 share %d B",
				sh, leaf, t1.Sub(t0)/time.Duration(len(quorum)), t2.Sub(t1), t3.Sub(t2), t4.Sub(t3)/time.Duration(len(quorum)-1), t5.Sub(t4), t6.Sub(t5), len(first))
		}
	}
}
