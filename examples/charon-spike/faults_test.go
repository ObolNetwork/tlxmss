// Copyright © 2026 Obol Labs Inc. SPDX-License-Identifier: MIT OR Apache-2.0

//go:build pqspike

package pqspike

import (
	"context"
	"encoding/binary"
	"fmt"
	"os"
	"path/filepath"
	"sync"
	"testing"
	"time"

	"github.com/stretchr/testify/require"

	"github.com/obolnetwork/charon/core/qbft"
)

// instanceLedBy returns an instance from base up whose leader of round 1 is node, with n nodes.
func instanceLedBy(base int64, n, node int) int64 {
	for (base+1)%int64(n) != int64(node) {
		base++
	}

	return base
}

// TestCrashedNode asserts liveness with f = 1 at 3-of-4: with any one node crashed for the whole duty (also the
// leader of round 1), or running but silent, the other three decide and sign.
func TestCrashedNode(t *testing.T) {
	sh := shape3of4
	signers := openSigners(t, sh, t.TempDir())

	type tcase struct {
		name   string
		node   int
		leader bool
		silent bool
		leaf   uint32
	}

	var tests []tcase

	for k := range sh.n {
		tests = append(tests,
			tcase{name: fmt.Sprintf("crashed_%d_leader", k), node: k, leader: true, leaf: uint32(k)},
			tcase{name: fmt.Sprintf("crashed_%d", k), node: k, leaf: uint32(4 + k)},
		)
	}

	tests = append(tests,
		tcase{name: "silent_1_leader", node: 1, leader: true, silent: true, leaf: 8},
		tcase{name: "silent_2", node: 2, silent: true, leaf: 9},
	)

	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			audit := new(shareAudit)
			cfg := config(signers, ModePiggyback, 2*time.Millisecond)
			cfg.OnBroadcast = audit.observe

			if test.silent {
				cfg.Tamper = func(from, _ int, m Msg) (Msg, bool) { return m, from != test.node }
				cfg.TamperSig = func(from, _ int, m SigMsg) (SigMsg, bool) { return m, from != test.node }
			} else {
				cfg.Crashed = map[int]bool{test.node: true}
			}

			leader := test.node
			if !test.leader {
				leader = (test.node + 1) % sh.n
			}

			instance := instanceLedBy(7000+10*int64(test.leaf), sh.n, leader)
			p := Proposal{Root: rootFor(instance, test.name), Leaf: test.leaf}

			tctx, cancel := context.WithTimeout(context.Background(), 20*time.Second)
			defer cancel()

			results := RunDuty(tctx, cfg, instance, same(p, sh.n))
			live := liveNodes(sh.n, test.node)
			requireSignedBy(t, signers, p, results, live)
			require.Empty(t, audit.violations)

			for _, i := range live {
				require.Equal(t, maskOf(live), results[i].Quorum2, "node %d", i)
				require.False(t, results[i].Fallback, "node %d", i)

				if test.leader {
					require.GreaterOrEqual(t, results[i].DecidedRound, int64(2), "node %d", i)
				} else {
					require.Equal(t, int64(1), results[i].DecidedRound, "node %d", i)
				}
			}

			if test.silent && results[test.node].Err == nil {
				require.Equal(t, results[live[0]].Signature, results[test.node].Signature)
			}
		})
	}
}

// commitLog keeps the round-1-carrying COMMITs that the honest nodes broadcast, as the adversary sees them.
type commitLog struct {
	mu      sync.Mutex
	byz     int
	commits map[[2]int64]Msg // (source, round) -> COMMIT.
	// conflicts are honest nodes that COMMITted two values in one round, which QBFT never does.
	conflicts []string
	// prepares are the honest PREPAREs by (source, round).
	prepares map[[2]int64]Proposal
	audit    shareAudit
}

func newCommitLog(byz int) *commitLog {
	return &commitLog{byz: byz, commits: make(map[[2]int64]Msg), prepares: make(map[[2]int64]Proposal)}
}

func (l *commitLog) observe(m Msg) {
	l.audit.observe(m)

	if m.Type() == qbft.MsgPrepare && int(m.Source()) != l.byz {
		l.mu.Lock()
		l.prepares[[2]int64{m.Source(), m.Round()}] = m.Value()
		l.mu.Unlock()
	}

	if m.Type() != qbft.MsgCommit || len(m.Round1) == 0 || int(m.Source()) == l.byz {
		return
	}

	l.mu.Lock()
	defer l.mu.Unlock()

	key := [2]int64{m.Source(), m.Round()}
	if prev, ok := l.commits[key]; ok && prev.Value() != m.Value() {
		l.conflicts = append(l.conflicts, fmt.Sprintf("node %d round %d", key[0], key[1]))
	}

	l.commits[key] = m
}

// requireOnlyDecidedReconstructs checks, from the adversary's view, every way to combine rho from the honest
// COMMITs' round-1 shares with the Byzantine node's own share under any context: rho combines exactly when the honest
// shares come from COMMITs of one round, and then those COMMITs are all for the decided value. It returns the count of
// combinations that combine and of those tried.
func requireOnlyDecidedReconstructs(t *testing.T, signers []*Signer, byz int, instance int64, decided Proposal, l *commitLog) (int, int) {
	t.Helper()

	n, th := signers[0].Operators, signers[0].Threshold
	byNode := make(map[int][]Msg)

	for _, m := range l.commits {
		byNode[int(m.Source())] = append(byNode[int(m.Source())], m)
	}

	var ok, tried int

	for _, set := range Quorums(n, th) {
		members := Members(set)

		var honest []int

		for _, j := range members {
			if j != byz {
				honest = append(honest, j)
			}
		}

		// Every assignment of one COMMIT to each honest member of J.
		var walk func(k int, chosen []Msg)

		walk = func(k int, chosen []Msg) {
			if k < len(honest) {
				for _, m := range byNode[honest[k]] {
					walk(k+1, append(chosen, m))
				}

				return
			}

			rounds := make(map[int64]bool)
			for _, m := range chosen {
				rounds[m.Round()] = true
			}

			byzRounds := []int64{-1} // No Byzantine member.
			if set>>byz&1 == 1 {
				byzRounds = []int64{0, 99}
				for r := range rounds {
					byzRounds = append(byzRounds, r)
				}
			}

			for _, rb := range byzRounds {
				var shares [][ValueSize]byte

				h := 0

				for _, j := range members {
					if j == byz {
						share, err := signers[byz].Round1Share(decided.Leaf, members, Round1Context(instance, rb))
						require.NoError(t, err)

						shares = append(shares, share)

						continue
					}

					shares = append(shares, chosen[h].Round1[set])
					h++
				}

				_, err := signers[byz].CombineRound1(decided.Leaf, members, shares)
				tried++

				oneRound := len(rounds) == 1 && (rb == -1 || rounds[rb])
				require.Equal(t, oneRound, err == nil, "J %b rounds %v byzantine round %d: %v", set, rounds, rb, err)

				if err == nil {
					ok++

					for _, m := range chosen {
						require.Equal(t, decided, m.Value(), "rho combines from COMMITs of an undecided value")
					}
				}
			}
		}

		walk(0, nil)
	}

	require.Positive(t, ok, "rho of the decided value combines")

	return ok, tried
}

// requireRecords asserts that every honest node that signed recorded the decided root at the leaf, and that no
// honest node recorded another root there.
func requireRecords(t *testing.T, dir string, honest []int, decided Proposal, results []Result) {
	t.Helper()

	for _, i := range honest {
		b, ok, err := guardRoot(filepath.Join(dir, fmt.Sprintf("records-%d", i)), decided.Leaf)
		require.NoError(t, err)
		if !ok {
			require.Error(t, results[i].Err, "node %d signed without a record", i)
			continue
		}

		require.Equal(t, decided.Root[:], b, "node %d recorded another root", i)
	}
}

// guardRoot reads the root that the leaf guard of the records directory holds at leaf, as src/guard.rs lays out a
// record: magic, version, public key, signer-input digest, grind version, operator, first, last, state, floor, base,
// used bits, has-last, last leaf, last root, the roots of the window of 64 leaves, and a SHA-256.
func guardRoot(dir string, leaf uint32) ([]byte, bool, error) {
	const (
		operatorAt = 8 + 4 + PublicKeySize + 32 + 4
		firstAt    = operatorAt + 4
		stateAt    = operatorAt + 12
		baseAt     = stateAt + 1 + 4
		usedAt     = baseAt + 4
		hasLastAt  = usedAt + 8
		rootsAt    = hasLastAt + 1 + 4 + RootSize
	)

	paths, err := filepath.Glob(filepath.Join(dir, "leafguard-*"))
	if err != nil {
		return nil, false, err
	}

	for _, path := range paths {
		b, err := os.ReadFile(path)
		if err != nil {
			return nil, false, err
		}

		word := func(at int) uint32 { return binary.LittleEndian.Uint32(b[at:]) }
		if leaf < word(firstAt) || leaf > word(firstAt+4) {
			continue
		}

		base, used := word(baseAt), binary.LittleEndian.Uint64(b[usedAt:])
		if offset := leaf - base; leaf >= base && offset < 64 && used>>offset&1 == 1 {
			return b[rootsAt+RootSize*int(offset) : rootsAt+RootSize*int(offset+1)], true, nil
		}

		if b[hasLastAt] == 1 && word(hasLastAt+1) == leaf {
			return b[hasLastAt+5 : rootsAt], true, nil
		}

		return nil, false, nil
	}

	return nil, false, nil
}

// byzCase is a case of TestByzantine.
type byzCase struct {
	name string
	// instance is the duty's QBFT instance; the leader of round r is (instance + r) mod 4.
	instance int64
	local    [4][RootSize]byte
	decided  [RootSize]byte
	// minRound is the lowest round in which the honest nodes may decide.
	minRound int64
	// strict keeps the spike's default Compare (equality with the local root) instead of AnyRoot.
	strict bool
	// round1Commits, if set, are the honest nodes that must have sent a share-carrying COMMIT in round 1, so the
	// case is not vacuous.
	round1Commits []int64
	drop          func(from, to int, m Msg) bool
	tamper        func(signers []*Signer, instance int64) func(from, to int, m Msg) (Msg, bool)
	tamperSig     func(from, to int, m SigMsg) (SigMsg, bool)
	check         func(t *testing.T, results []Result, l *commitLog)
}

// TestByzantine runs 3-of-4 duties with node 3 Byzantine. Its QBFT engine runs the honest logic, and Tamper rewrites
// what it sends to each peer: equivocating proposals as leader, PREPAREs and COMMITs for another value, round-1 shares
// for another round, and garbage shares after the decision. Compare accepts any root at the duty's leaf (AnyRoot), so
// two roots really compete. In each case the honest nodes sign one root with a valid signature, record no other root
// at the leaf, put no round-1 share outside a COMMIT, and from the adversary's view rho combines only from t COMMITs of
// one round, all of the decided value.
func TestByzantine(t *testing.T) {
	const byz = 3

	sh := shape3of4
	honest := []int{0, 1, 2}
	a, b := rootFor(1, "byzantine-A"), rootFor(2, "byzantine-B")

	// swap rewrites the value (and prepared value) A of a message to B.
	swap := func(m Msg) Msg {
		if m.value.Root == a {
			m.value.Root = b
		}

		if m.pv.Root == a {
			m.pv.Root = b
		}

		return m
	}

	tests := []byzCase{
		{
			// Node 3 leads round 1 and proposes A to nodes 0 and 1 and B to node 2, then PREPAREs and COMMITs B
			// (with its round-1 shares) to node 2. Only A gets 3 PREPAREs.
			name:     "equivocating_leader",
			instance: 8002,
			local:    [4][RootSize]byte{a, a, a, a},
			decided:  a,
			minRound: 1,
			tamper: func([]*Signer, int64) func(from, to int, m Msg) (Msg, bool) {
				return func(from, to int, m Msg) (Msg, bool) {
					if from == byz && to == 2 {
						return swap(m), true
					}

					return m, true
				}
			},
		},
		{
			// Node 3 leads round 1 with local A and nodes 1 and 2 hold B: it proposes A to node 0 and B to nodes 1
			// and 2, and sends each side the matching PREPAREs and COMMITs. B is decided.
			name:     "equivocating_leader_split_inputs",
			instance: 8002 + 4,
			local:    [4][RootSize]byte{a, b, b, a},
			decided:  b,
			minRound: 1,
			tamper: func([]*Signer, int64) func(from, to int, m Msg) (Msg, bool) {
				return func(from, to int, m Msg) (Msg, bool) {
					if from == byz && to != 0 {
						return swap(m), true
					}

					return m, true
				}
			},
		},
		{
			// Round 1 (leader node 2): only nodes 0 and 1 get the PREPAREs, so they alone prepare A and COMMIT A with
			// their shares, which only node 3 receives. Node 3 now holds two honest round-1 shares of round 1 and
			// its own, so it can combine rho. As leader of round 2 it proposes B with the round-change
			// justification of A; the honest nodes reject it, and round 3 (leader node 0) decides A, the value
			// that was locked when rho became combinable.
			name:          "byzantine_leader_after_rho_combinable",
			round1Commits: []int64{0, 1},
			instance:      8005,
			local:         [4][RootSize]byte{a, a, a, b},
			decided:       a,
			minRound:      3,
			drop: func(from, to int, m Msg) bool {
				if from == to || m.Round() != 1 {
					return false
				}

				return (m.Type() == qbft.MsgPrepare && to != 0 && to != 1) || (m.Type() == qbft.MsgCommit && to != byz)
			},
			tamper: func([]*Signer, int64) func(from, to int, m Msg) (Msg, bool) {
				return func(from, _ int, m Msg) (Msg, bool) {
					if from == byz && m.Round() >= 2 {
						return swap(m), true
					}

					return m, true
				}
			},
			check: func(t *testing.T, results []Result, _ *commitLog) {
				t.Helper()

				for _, i := range []int{0, 1, 2} {
					require.GreaterOrEqual(t, results[i].DecidedRound, int64(3))
				}
			},
		},
		{
			// The interleaving of the write-up at 3-of-4. Round 1 (leader node 1, value A): only node 0 gets the
			// PREPAREs, so only node 0 prepares A and releases its round-1 shares of round 1 on its COMMIT. Node 0
			// is cut off in round 2, so the round-change quorum {1, 2, 3} has no prepared value, and node 2 leads
			// round 2 with its own B, which is decided. Node 0's shares of round 1 combine with no others.
			name:          "one_honest_share_released_then_other_value",
			round1Commits: []int64{0},
			instance:      8008,
			local:         [4][RootSize]byte{a, a, b, b},
			decided:       b,
			minRound:      2,
			drop: func(from, to int, m Msg) bool {
				if from == to {
					return false
				}

				return (m.Round() == 1 && m.Type() == qbft.MsgPrepare && to != 0) || (from == 0 && m.Round() == 2)
			},
		},
		{
			// Node 3 attaches round-1 shares of the next round to its COMMITs, and sends garbage round-1 and round-2
			// shares after the decision. Node 2's COMMITs do not reach nodes 0 and 1, so their decided COMMITs are
			// {0, 1, 3} and rho does not combine from them: they fall back to the round-1 shares that each node sends
			// after its decision, and the round-2 quorum is {0, 1, 2}.
			name:     "bad_shares",
			instance: 8011,
			local:    [4][RootSize]byte{a, a, a, a},
			decided:  a,
			minRound: 1,
			drop: func(from, to int, m Msg) bool {
				return from == 2 && (to == 0 || to == 1) && m.Type() == qbft.MsgCommit
			},
			tamper: func(signers []*Signer, instance int64) func(from, to int, m Msg) (Msg, bool) {
				return func(from, _ int, m Msg) (Msg, bool) {
					if from != byz || m.Type() != qbft.MsgCommit || len(m.Round1) == 0 {
						return m, true
					}

					shares, err := round1Shares(signers[byz], m.value.Leaf, 3, 4, Round1Context(instance, m.round+1))
					if err != nil {
						panic(err)
					}

					m.Round1 = shares

					return m, true
				}
			},
			tamperSig: func(from, _ int, m SigMsg) (SigMsg, bool) {
				if from != byz {
					return m, true
				}

				data := make([]byte, len(m.Data))
				for k := range data {
					data[k] = m.Data[k] ^ 0x5a
				}

				m.Data = data

				return m, true
			},
			check: func(t *testing.T, results []Result, _ *commitLog) {
				t.Helper()

				for _, i := range []int{0, 1} {
					require.True(t, results[i].Fallback, "node %d", i)
				}

				for _, i := range []int{0, 1, 2} {
					require.Equal(t, uint32(0b0111), results[i].Quorum2, "node %d", i)
				}
			},
		},
	}

	tests = append(tests, byzCase{
		// charon's compareFailureRound shortcut, with the default (strict) Compare. Node 1 holds B and its Compare
		// fails on A in round 1 (leader node 2), so it accepts a PRE-PREPARE of round 2 with no justification. Only
		// nodes 0 and 2 get the PREPAREs of round 1, so they prepare A and COMMIT A with their shares, which only
		// node 3 receives: node 3 can combine rho. As leader of round 2, node 3 proposes B with no justification
		// and PREPAREs B. Node 1 accepts and PREPAREs B (the shortcut is hit), nodes 0 and 2 drop it, so B gets 2
		// PREPAREs of the 3 it needs; round 3 (leader node 0) decides A. Node 3 is honest from round 3 on, since
		// with node 1's strict Compare refusing A nothing else could reach 3 PREPAREs.
		name:          "compare_failure_shortcut",
		instance:      8013,
		local:         [4][RootSize]byte{a, b, a, a},
		decided:       a,
		minRound:      3,
		strict:        true,
		round1Commits: []int64{0, 2},
		drop: func(from, to int, m Msg) bool {
			if from == to || m.Round() != 1 {
				return false
			}

			return (m.Type() == qbft.MsgPrepare && to != 0 && to != 2) || (m.Type() == qbft.MsgCommit && to != byz)
		},
		tamper: func([]*Signer, int64) func(from, to int, m Msg) (Msg, bool) {
			return func(from, _ int, m Msg) (Msg, bool) {
				if from != byz || m.Round() != 2 {
					return m, true
				}

				m = swap(m)
				if m.Type() == qbft.MsgPrePrepare {
					m.just = nil
				}

				return m, true
			}
		},
		check: func(t *testing.T, _ []Result, l *commitLog) {
			t.Helper()

			l.mu.Lock()
			defer l.mu.Unlock()

			require.Equal(t, b, l.prepares[[2]int64{1, 2}].Root, "node 1 PREPAREs B in round 2 through the shortcut")
			require.Equal(t, a, l.prepares[[2]int64{0, 3}].Root)
		},
	})

	for k, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			dir := t.TempDir()
			signers := openSigners(t, sh, dir)
			leaf := uint32(k)

			log := newCommitLog(byz)
			cfg := config(signers, ModePiggyback, 2*time.Millisecond)
			cfg.AnyRoot = !test.strict
			cfg.OnBroadcast = log.observe
			cfg.Drop = test.drop
			cfg.TamperSig = test.tamperSig

			if test.tamper != nil {
				cfg.Tamper = test.tamper(signers, test.instance)
			}

			local := make([]Proposal, sh.n)
			for i := range local {
				local[i] = Proposal{Root: test.local[i], Leaf: leaf}
			}

			tctx, cancel := context.WithTimeout(context.Background(), 30*time.Second)
			defer cancel()

			results := RunDuty(tctx, cfg, test.instance, local)
			decided := Proposal{Root: test.decided, Leaf: leaf}

			requireSignedBy(t, signers, decided, results, honest)
			require.Empty(t, log.audit.violations)
			require.Empty(t, log.conflicts)
			requireRecords(t, dir, honest, decided, results)

			for _, i := range honest {
				require.GreaterOrEqual(t, results[i].DecidedRound, test.minRound, "node %d", i)
			}

			if test.check != nil {
				test.check(t, results, log)
			}

			for _, i := range test.round1Commits {
				_, ok := log.commits[[2]int64{i, 1}]
				require.True(t, ok, "node %d sent a share-carrying COMMIT in round 1", i)
			}

			var inRound1 []int64
			for key := range log.commits {
				if key[1] == 1 {
					inRound1 = append(inRound1, key[0])
				}
			}

			if test.round1Commits != nil {
				require.ElementsMatch(t, test.round1Commits, inRound1)
			}

			ok, tried := requireOnlyDecidedReconstructs(t, signers, byz, test.instance, decided, log)

			rounds := make(map[int64][]int64)
			for key := range log.commits {
				rounds[key[1]] = append(rounds[key[1]], key[0])
			}

			t.Logf("decided rounds %d/%d/%d, fallback %v/%v/%v, honest COMMITs with shares by round %v, rho combines in %d of %d adversary combinations",
				results[0].DecidedRound, results[1].DecidedRound, results[2].DecidedRound,
				results[0].Fallback, results[1].Fallback, results[2].Fallback, rounds, ok, tried)
		})
	}
}
