module

public import ThresholdLeanXmssDkg.Mpc.Ceremonies
public import ThresholdLeanXmssDkg.Proofs.Mpc.Instr
public import ThresholdLeanXmssDkg.Proofs.Reduction

/-!
# Seed generation and ceremony games

The games assign term seeds and pair keys, run a tree generation, and take the broadcast vote of
Goldwasser and Lindell.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} {P : Type}

/-! ## The trusted start -/

/-- **Dealing**. The trusted setup supplies real and emulated term seeds and the pair keys used
for replicated sharing (CDI05). -/
structure Dealing (C : Committee) where
  seed : C.Term → Seed
  fresh : C.Term → Seed
  pair : C.Pair → Seed

/-- A uniform seed for each term. -/
def sampleSeeds : ProbComp (C.Term → Seed) :=
  (fun s T => Tsig.lanes4 (s T)) <$> ($ᵗ (C.Term → BitVec 256))

/-- The seeds of the emulation. A term that the coalition holds keeps its seed. -/
def Dealing.emuSeeds (dealing : Dealing C) (D : Coalition C) : C.Term → Seed := fun T =>
  if KnownTo D.1 T then dealing.seed T else dealing.fresh T

/-- The keys of operator `i` on the public parameter `param`, the seeds `seeds` and the pair keys
`pair`. -/
def keysOn (param : PublicParam) (seeds : C.Term → Seed) (pair : C.Pair → Seed) (i : C.Party) :
    Tsig.Keys C :=
  ⟨param, fun T => if i ∈ C.holders T then seeds T else zeroSeed,
    fun j => if h : j = i then zeroSeed else pair (C.pairOf i j (Ne.symm h))⟩

/-! ## The DKG game with sessions -/

section Session

variable (hash : Hash C (OracleComp (unifSpec + hs))) (circuits : Circuits) (settings : Settings)
  (D : Coalition C) (runLimit : ℕ)
  (program : ℕ → C.Party → OperatorState C → Tree → PartyM hs C E RealSpec TreeOutput)

/-- The session of attempt `attempt` of a tree. Each operator counts the votes of the tree on the
broadcast channel, so the honest operators have one session. -/
def sessionOf : Tree → ℕ → ℕ
  | .top, attempt => Nat.pair 0 attempt
  | .bottom b, attempt => Nat.pair (b.val + 1) attempt

/-- A ceremony runs the tree generation and takes the broadcast vote of Goldwasser and Lindell.
The flag records the monitor before the vote and any split after it. -/
def sessionRun (A : NetAdversary hs C E) (monitor : TreeMonitor hs C) (tree : Tree) :
    RealM C A.State (OracleComp (unifSpec + hs)) Unit := do
  let s ← get
  let (state, outputs) ← StateT.lift (executePhase publicRoles D A (treeFuel circuits settings)
    s.adversary fun i => program (sessionOf tree (s.runs tree)) i (s.operators i) tree)
  let bad ← StateT.lift (monitor (fun i => (s.operators i).keys) tree outputs)
  let (state, ok) ← StateT.lift (voteRound publicRoles D A state fun i =>
    (outputs i).bind (treeVote hash tree))
  set (afterRun D s state outputs bad ok tree)

/-- The seed generation of the honest operators against the coalition, and its vote. -/
def seedPhase (A : NetAdversary hs C E) :
    OracleComp (unifSpec + hs) (A.State × (C.Party → Option (Tsig.Keys C)) × Bool) := do
  let state ← A.start
  let (state, keys) ← executePhase publicRoles D A setupRounds state fun i =>
    (seedGen hash i : PartyM hs C E RealSpec (Tsig.Keys C))
  let (state, ok) ← voteRound publicRoles D A state fun i => (keys i).map fun k =>
    hash.voteSeed k.publicParam
  pure (state, keys, ok)

end Session

section Dkg

variable (hash : Hash C (OracleComp (unifSpec + hs))) [Field E] [Algebra Bit E] (K : Constants C E)
  (circuits : Circuits) (settings : Settings) (D : Coalition C) (runLimit : ℕ)

/-- For signing, the emulated operator keeps its setup keys except for held terms that the
coalition lacks. Those terms use the dealer's fresh seeds. -/
def dealtKeys (fresh : C.Term → Seed) (i : C.Party) (keys : Tsig.Keys C) : Tsig.Keys C :=
  { keys with seed := fun T =>
      if KnownTo D.1 T ∨ i ∉ C.holders T then keys.seed T else fresh T }

end Dkg

/-! ## The probability of a game -/

/-- The probability that a game of the stream world outputs `true`, with the hash oracles lazy
from `cache` and the streams under the hidden keys from a lazy random function. -/
def streamAccepts [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] (cache : hs.QueryCache)
    (game : OracleComp (unifSpec + StreamWorld hs C) Bool) : ℝ :=
  let impl : QueryImpl (unifSpec + StreamWorld hs C)
      (StateT (hs.QueryCache × (StreamInput C →ₒ Bit).QueryCache) ProbComp) := fun t =>
    match t with
    | .inl n => StateT.lift (query (spec := unifSpec) n)
    | .inr (.inl x) => StateT.mk fun s =>
        (fun r => (r.1, (r.2, s.2))) <$> (hs.randomOracle x).run s.1
    | .inr (.inr x) => StateT.mk fun s =>
        (fun r => (r.1, (s.1, r.2))) <$> ((StreamInput C →ₒ Bit).randomOracle x).run s.2
  (Pr{let b ← (simulateQ impl game).run' (cache, ∅)}[b = true]).toReal

end ThresholdLeanXmss.Mpc
