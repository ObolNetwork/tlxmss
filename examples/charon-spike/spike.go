// Copyright © 2026 Obol Labs Inc. SPDX-License-Identifier: MIT OR Apache-2.0

//go:build pqspike

package pqspike

import (
	"context"
	"crypto/sha256"
	"encoding/binary"
	"fmt"
	"math/bits"
	"os"
	"sync"
	"sync/atomic"
	"time"

	"github.com/obolnetwork/charon/app/errors"
	"github.com/obolnetwork/charon/app/z"
	"github.com/obolnetwork/charon/core/qbft"
)

// debug prints the QBFT events to stderr, with PQSPIKE_DEBUG=1.
var debug = os.Getenv("PQSPIKE_DEBUG") == "1"

// Proposal is the value that QBFT decides: the signing root of the duty data and the leaf that signs it.
type Proposal struct {
	Root [RootSize]byte
	Leaf uint32
}

// Mode selects how round 1 runs.
type Mode int

const (
	// ModePiggyback releases each node's round-1 share inside its QBFT COMMIT; after the decision one round-2
	// exchange follows.
	ModePiggyback Mode = iota
	// ModeTwoRound is the baseline: QBFT decides, then a round-1 exchange and a round-2 exchange follow.
	ModeTwoRound
)

func (m Mode) String() string {
	if m == ModePiggyback {
		return "commit-piggyback"
	}

	return "two-round"
}

// Msg is a QBFT message that can carry round-1 shares. Only a COMMIT carries them, keyed by the bitmask of the quorum
// J that they are for.
type Msg struct {
	typ      qbft.MsgType
	instance int64
	source   int64
	round    int64
	value    Proposal
	pr       int64
	pv       Proposal
	just     []qbft.Msg[int64, Proposal, Proposal]
	Round1   map[uint32][ValueSize]byte
}

var _ qbft.Msg[int64, Proposal, Proposal] = Msg{}

func (m Msg) Type() qbft.MsgType                                   { return m.typ }
func (m Msg) Instance() int64                                      { return m.instance }
func (m Msg) Source() int64                                        { return m.source }
func (m Msg) Round() int64                                         { return m.round }
func (m Msg) Value() Proposal                                      { return m.value }
func (m Msg) ValueSource() (Proposal, error)                       { return m.value, nil }
func (m Msg) PreparedRound() int64                                 { return m.pr }
func (m Msg) PreparedValue() Proposal                              { return m.pv }
func (m Msg) Justification() []qbft.Msg[int64, Proposal, Proposal] { return m.just }

// Round1Context is the 32-byte mask context of a round-1 share released in the COMMIT of a QBFT round of an instance.
// Binding the round means shares of COMMITs of different rounds do not combine, so t shares that combine come from t
// COMMITs of one round, that is t nodes prepared on one value in that round; with t + Q > n + f that value is the only
// one that can still be decided. Round 0 is the post-decision exchange of the two-round baseline.
func Round1Context(instance, round int64) [32]byte {
	var b [16]byte
	binary.LittleEndian.PutUint64(b[:8], uint64(instance))
	binary.LittleEndian.PutUint64(b[8:], uint64(round))

	return sha256.Sum256(append([]byte("charon/pqspike/round1/v0"), b[:]...))
}

// Quorums returns the bitmasks of all t-subsets of n nodes, in increasing order.
func Quorums(n, t int) []uint32 {
	var resp []uint32

	for set := uint32(0); set < 1<<n; set++ {
		if bits.OnesCount32(set) == t {
			resp = append(resp, set)
		}
	}

	return resp
}

// Members returns the node indexes of a quorum bitmask, in increasing order.
func Members(set uint32) []int {
	var resp []int

	for j := range 32 {
		if set>>j&1 == 1 {
			resp = append(resp, j)
		}
	}

	return resp
}

// Config is a cluster of in-process nodes.
type Config struct {
	Signers []*Signer
	// Delay is the emulated one-way delay of each message between two nodes. A node's messages to itself are not
	// delayed.
	Delay time.Duration
	// RoundTimeout is the QBFT timeout of round 1; round r times out after r times this.
	RoundTimeout time.Duration
	Mode         Mode
	// AnyRoot makes Compare accept a leader's proposal of any root at the duty's leaf, not only the local root, as
	// when beacon nodes return different duty data. The Byzantine tests use it so that two roots really compete.
	AnyRoot bool
	// Crashed nodes do not run at all for the duty; messages to them are lost.
	Crashed map[int]bool
	// Drop, if set, drops the QBFT message m from node from to node to.
	Drop func(from, to int, m Msg) bool
	// Tamper, if set, rewrites the QBFT message m from node from to node to, or drops it if it returns false. It
	// emulates a Byzantine sender: it must not change the source, since a real transport authenticates the sender.
	Tamper func(from, to int, m Msg) (Msg, bool)
	// TamperSig, if set, does the same for the messages of the signing exchanges after the decision.
	TamperSig func(from, to int, m SigMsg) (SigMsg, bool)
	// OnBroadcast, if set, sees each QBFT message that a node broadcasts, before any Drop or Tamper.
	OnBroadcast func(m Msg)
}

// Result is one node's outcome of a duty.
type Result struct {
	Signature [SignatureSize]byte
	Err       error
	// Elapsed is the time from the start of the duty to this node's signature.
	Elapsed time.Duration
	// Decided is the time from the start of the duty to this node's QBFT decision.
	Decided time.Duration
	// DecidedRound is the QBFT round of the decision.
	DecidedRound int64
	// Value is the decided value.
	Value Proposal
	// Rho is the combined rho of the leaf.
	Rho [ValueSize]byte
	// Quorum1 is the bitmask of the quorum J whose round-1 shares gave rho, Quorum2 the one whose round-2 shares
	// gave the signature.
	Quorum1, Quorum2 uint32
	// Fallback is true if rho did not combine from the decided COMMITs and came from the round-1 shares sent after
	// the decision.
	Fallback bool
}

// SigMsg is a message of the signing exchanges after the decision.
type SigMsg struct {
	// Kind is 1 for a round-1 share sent after the decision, 2 for a round-2 share.
	Kind   int
	Source int
	// Round is the QBFT round in the mask context of a round-1 share: always 0, the post-decision context, which no
	// COMMIT uses (QBFT rounds start at 1).
	Round  int64
	Quorum uint32
	Data   []byte
}

// RunDuty runs one QBFT instance among the nodes, each with its own local proposal, then the signing; it returns each
// node's result once all nodes that are not crashed have one, or ctx ends.
func RunDuty(ctx context.Context, cfg Config, instance int64, local []Proposal) []Result {
	n := len(cfg.Signers)
	t := cfg.Signers[0].Threshold

	ctx, cancel := context.WithCancel(ctx)
	defer cancel()

	qbftIn := make([]chan qbft.Msg[int64, Proposal, Proposal], n)
	sigIn := make([]chan SigMsg, n)

	for i := range n {
		qbftIn[i] = make(chan qbft.Msg[int64, Proposal, Proposal], 4096)
		sigIn[i] = make(chan SigMsg, 4096)
	}

	deliver := func(from, to int, f func()) {
		if cfg.Crashed[to] {
			return
		}

		if from == to || cfg.Delay == 0 {
			f()
			return
		}

		time.AfterFunc(cfg.Delay, f)
	}

	sendSig := func(from int, m SigMsg) {
		for to := range n {
			m := m
			if cfg.TamperSig != nil && from != to {
				var ok bool
				if m, ok = cfg.TamperSig(from, to, m); !ok {
					continue
				}
			}

			deliver(from, to, func() {
				select {
				case sigIn[to] <- m:
				case <-ctx.Done():
				}
			})
		}
	}

	start := time.Now()
	results := make([]Result, n)

	var (
		wg     sync.WaitGroup // QBFT runs.
		signWG sync.WaitGroup // Signings.
		done   sync.WaitGroup // Nodes with a result.
	)

	for i := range n {
		if cfg.Crashed[i] {
			results[i].Err = errors.New("crashed")
			continue
		}

		done.Add(1)

		signer := cfg.Signers[i]
		leaf := local[i].Leaf

		var decideOnce sync.Once

		defn := qbft.Definition[int64, Proposal, Proposal]{
			IsLeader: func(instance, round, process int64) bool {
				return (instance+round)%int64(n) == process
			},
			NewTimer: func(round int64) (<-chan time.Time, func()) {
				timer := time.NewTimer(cfg.RoundTimeout * time.Duration(round))
				return timer.C, func() { timer.Stop() }
			},
			Compare: func(ctx context.Context, msg qbft.Msg[int64, Proposal, Proposal], inputCh <-chan Proposal, input Proposal, returnErr chan error, returnValue chan Proposal) {
				if input == (Proposal{}) {
					select {
					case input = <-inputCh:
						returnValue <- input
					case <-ctx.Done():
						returnErr <- ctx.Err()
						return
					}
				}
				// The leaf is a function of the duty, so a leader cannot make nodes release shares at another leaf.
				if msg.Value().Leaf != input.Leaf || (!cfg.AnyRoot && msg.Value() != input) {
					returnErr <- errors.New("leader proposal differs from local duty data or leaf")
					return
				}
				returnErr <- nil
			},
			Decide: func(_ context.Context, _ int64, value Proposal, round int64, qcommit []qbft.Msg[int64, Proposal, Proposal]) {
				decideOnce.Do(func() {
					results[i].Decided = time.Since(start)
					results[i].DecidedRound = round
					results[i].Value = value

					signWG.Go(func() {
						defer done.Done()

						out := sign(ctx, cfg, signer, instance, value, round, qcommit, sigIn[i], sendSig)
						out.Decided, out.DecidedRound, out.Value = results[i].Decided, round, value
						out.Elapsed = time.Since(start)
						results[i] = out
					})
				})
			},
			LogUponRule: func(_ context.Context, _ int64, process, round int64, msg qbft.Msg[int64, Proposal, Proposal], rule qbft.UponRule) {
				if debug {
					fmt.Fprintf(os.Stderr, "%v node %d r%d rule %v on %v from %d r%d\n", time.Since(start).Round(time.Millisecond), process, round, rule, msg.Type(), msg.Source(), msg.Round())
				}
			},
			LogRoundChange: func(context.Context, int64, int64, int64, int64, qbft.UponRule, []qbft.Msg[int64, Proposal, Proposal]) {
			},
			LogUnjust: func(context.Context, int64, int64, qbft.Msg[int64, Proposal, Proposal]) {},
			Nodes:     n,
			FIFOLimit: 100,
		}

		transport := qbft.Transport[int64, Proposal, Proposal]{
			Broadcast: func(ctx context.Context, typ qbft.MsgType, instance, source, round int64, value Proposal, pr int64, pv Proposal, just []qbft.Msg[int64, Proposal, Proposal]) error {
				// Clear nested justifications, as charon's wire format does (core/consensus/qbft/msg.go).
				flat := make([]qbft.Msg[int64, Proposal, Proposal], 0, len(just))
				for _, j := range just {
					jm, ok := j.(Msg)
					if !ok {
						return errors.New("unexpected message type")
					}

					jm.just = nil
					flat = append(flat, jm)
				}

				m := Msg{typ: typ, instance: instance, source: source, round: round, value: value, pr: pr, pv: pv, just: flat}

				// The hook: a COMMIT is broadcast only from UponQuorumPrepares, so this node holds a prepared
				// certificate for value in this round. Attach the round-1 share for each quorum J that contains this
				// node, only at the leaf of this duty.
				if typ == qbft.MsgCommit && cfg.Mode == ModePiggyback && value.Leaf == leaf {
					shares, err := round1Shares(signer, leaf, t, n, Round1Context(instance, round))
					if err != nil {
						return err
					}

					m.Round1 = shares
				}

				if debug {
					fmt.Fprintf(os.Stderr, "%v node %d bcast %v r%d pr%d just=%d shares=%d\n", time.Since(start).Round(time.Millisecond), i, typ, round, pr, len(just), len(m.Round1))
				}

				if cfg.OnBroadcast != nil {
					cfg.OnBroadcast(m)
				}

				for to := range n {
					if cfg.Drop != nil && cfg.Drop(i, to, m) {
						continue
					}

					m := m
					if cfg.Tamper != nil && i != to {
						var ok bool
						if m, ok = cfg.Tamper(i, to, m); !ok {
							continue
						}
					}

					deliver(i, to, func() {
						select {
						case qbftIn[to] <- m:
						case <-ctx.Done():
						}
					})
				}

				return nil
			},
			Receive: qbftIn[i],
		}

		wg.Go(func() {
			_ = qbft.Run(ctx, defn, transport, instance, int64(i), qbft.InputValue(local[i]), qbft.InputValueSource(local[i]))
		})
	}

	waited := make(chan struct{})

	go func() {
		done.Wait()
		close(waited)
	}()

	select {
	case <-waited:
	case <-ctx.Done():
	}

	cancel()
	wg.Wait()
	signWG.Wait()

	for i := range results {
		if results[i].Err == nil && results[i].Elapsed == 0 {
			results[i].Err = errors.New("no decision")
		}
	}

	return results
}

// round1Shares returns this node's round-1 share for each t-subset J that contains it, keyed by J's bitmask.
func round1Shares(signer *Signer, leaf uint32, t, n int, context [ContextSize]byte) (map[uint32][ValueSize]byte, error) {
	resp := make(map[uint32][ValueSize]byte)

	for _, set := range Quorums(n, t) {
		if set>>signer.ID&1 == 0 {
			continue
		}

		share, err := signer.Round1Share(leaf, Members(set), context)
		if err != nil {
			return nil, err
		}

		resp[set] = share
	}

	return resp, nil
}

// rhoFromCommits combines rho from the round-1 shares on the decided COMMITs: those of the decided round and value,
// for each quorum J whose members all have such a COMMIT, until one combines. A Byzantine member can put shares on
// its COMMIT that do not combine, so a failing J is skipped; at Q = t a qcommit covers exactly one J, so that can
// leave no rho, and the caller falls back to the round-1 shares sent after the decision.
func rhoFromCommits(signer *Signer, value Proposal, round int64, qcommit []qbft.Msg[int64, Proposal, Proposal]) ([ValueSize]byte, uint32, error) {
	commits := make(map[int]Msg)

	for _, q := range qcommit {
		m, ok := q.(Msg)
		if !ok || m.typ != qbft.MsgCommit || m.round != round || m.value != value {
			continue
		}

		commits[int(m.source)] = m
	}

	err := errors.New("no quorum of round-1 shares in the decided commits")

	for _, set := range Quorums(signer.Operators, signer.Threshold) {
		var shares [][ValueSize]byte

		for _, j := range Members(set) {
			share, ok := commits[j].Round1[set]
			if !ok {
				break
			}

			shares = append(shares, share)
		}

		if len(shares) != signer.Threshold {
			continue
		}

		rho, cerr := signer.CombineRound1(value.Leaf, Members(set), shares)
		if cerr == nil {
			return rho, set, nil
		}

		err = cerr
	}

	return [ValueSize]byte{}, 0, err
}

type collectorKey struct {
	kind   int
	round  int64
	quorum uint32
}

// collector gathers the shares of the signing exchanges by kind, round and quorum, then by source, and tracks the
// quorums that are complete and not yet tried with their current shares.
type collector struct {
	shares map[collectorKey]map[int][]byte
	dirty  map[collectorKey]bool
}

func newCollector() *collector {
	return &collector{shares: make(map[collectorKey]map[int][]byte), dirty: make(map[collectorKey]bool)}
}

func (c *collector) add(m SigMsg) {
	k := collectorKey{kind: m.Kind, round: m.Round, quorum: m.Quorum}
	if c.shares[k] == nil {
		c.shares[k] = make(map[int][]byte)
	}

	c.shares[k][m.Source] = m.Data
	c.dirty[k] = true
}

// next returns a complete quorum of kind and round that was not tried with its current shares, with the shares in
// quorum order, and marks it tried.
func (c *collector) next(kind int, round int64) (uint32, [][]byte, bool) {
	for k := range c.dirty {
		if k.kind != kind || k.round != round {
			continue
		}

		members := Members(k.quorum)
		bySource := c.shares[k]

		if len(bySource) < len(members) {
			continue
		}

		delete(c.dirty, k)

		shares := make([][]byte, 0, len(members))
		for _, j := range members {
			shares = append(shares, bySource[j])
		}

		return k.quorum, shares, true
	}

	return 0, nil, false
}

// sign runs the signing of a node after its decision of value in round: rho from the decided COMMITs (or from the
// round-1 shares sent after the decision), then one round-2 exchange, to the verified signature.
//
// Each node also sends its round-1 shares under the post-decision context (round 0, as the baseline) with its
// round-2 shares, in the same hop. That is safe, since the value is decided, and lets a node whose decided COMMITs
// do not combine (a Byzantine member's shares) get rho from them; it sends its round 2 once it has rho. The context
// is not the decided round, since honest nodes can decide on COMMITs of different rounds.
func sign(ctx context.Context, cfg Config, signer *Signer, instance int64, value Proposal, round int64,
	qcommit []qbft.Msg[int64, Proposal, Proposal], inbox <-chan SigMsg, send func(int, SigMsg),
) Result {
	var (
		res     Result
		haveRho bool
		c       = newCollector()
		n       = signer.Operators
		t       = signer.Threshold
		r1Round int64 // The post-decision context.
	)

	fail := func(err error) Result {
		res.Err = err
		return res
	}

	if cfg.Mode == ModePiggyback {
		rho, set, err := rhoFromCommits(signer, value, round, qcommit)
		if err == nil {
			res.Rho, res.Quorum1, haveRho = rho, set, true
		} else {
			res.Fallback = true
		}
	}

	sendRound2 := func() error {
		// One round-2 share for each quorum J that contains this node, so any t nodes that decided complete a
		// quorum in one hop.
		for _, set := range Quorums(n, t) {
			if set>>signer.ID&1 == 0 {
				continue
			}

			share, err := signer.Round2Shares(value.Leaf, value.Root, Members(set), res.Rho)
			if err != nil {
				return err
			}

			send(signer.ID, SigMsg{Kind: 2, Source: signer.ID, Quorum: set, Data: share})
		}

		return nil
	}

	r1, err := round1Shares(signer, value.Leaf, t, n, Round1Context(instance, r1Round))
	if err != nil {
		return fail(err)
	}

	for set, share := range r1 {
		send(signer.ID, SigMsg{Kind: 1, Source: signer.ID, Round: r1Round, Quorum: set, Data: share[:]})
	}

	if haveRho {
		if err := sendRound2(); err != nil {
			return fail(err)
		}
	}

	for {
		for !haveRho {
			set, parts, ok := c.next(1, r1Round)
			if !ok {
				break
			}

			shares := make([][ValueSize]byte, len(parts))
			for k, p := range parts {
				copy(shares[k][:], p)
			}

			rho, err := signer.CombineRound1(value.Leaf, Members(set), shares)
			if err != nil {
				continue // A Byzantine member's share; wait for another quorum.
			}

			res.Rho, res.Quorum1, haveRho = rho, set, true

			if err := sendRound2(); err != nil {
				return fail(err)
			}
		}

		for haveRho {
			set, parts, ok := c.next(2, 0)
			if !ok {
				break
			}

			sig, err := signer.CombineRound2(value.Leaf, value.Root, Members(set), res.Rho, parts)
			if err != nil || !Verify(signer.PublicKey, value.Root, sig[:]) {
				continue // A Byzantine member's share; wait for another quorum.
			}

			res.Signature, res.Quorum2 = sig, set

			return res
		}

		select {
		case m := <-inbox:
			c.add(m)
		case <-ctx.Done():
			return fail(ctx.Err())
		}
	}
}

// CheckShares returns an error if a round-1 share appears anywhere but on a COMMIT, at the top level or in the
// justification of a DECIDED message.
func CheckShares(m qbft.Msg[int64, Proposal, Proposal]) error {
	return checkShares(m, false, false)
}

func checkShares(q qbft.Msg[int64, Proposal, Proposal], nested, underDecided bool) error {
	m, ok := q.(Msg)
	if !ok {
		return errors.New("unexpected message type")
	}

	if len(m.Round1) > 0 {
		if m.typ != qbft.MsgCommit {
			return errors.New("round-1 share on a non-COMMIT message", z.Str("type", m.typ.String()))
		}

		if nested && !underDecided {
			return errors.New("round-1 share on a COMMIT nested outside a DECIDED message")
		}
	}

	for _, j := range m.just {
		if err := checkShares(j, true, m.typ == qbft.MsgDecided); err != nil {
			return err
		}
	}

	return nil
}

type durationCounter struct{ ns atomic.Int64 }

func newDurationCounter() *durationCounter { return &durationCounter{} }

func (d *durationCounter) since(t time.Time) { d.ns.Add(int64(time.Since(t))) }

// Take returns the accumulated duration and resets it.
func (d *durationCounter) Take() time.Duration { return time.Duration(d.ns.Swap(0)) }

// CgoTime returns the time spent in the Rust steps since the last call, summed over all nodes.
func CgoTime() time.Duration { return cgoTime.Take() }
