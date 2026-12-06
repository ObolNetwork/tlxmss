module

public import ThresholdLeanXmssDkg.Proofs.TreeGeneration.Keyed

/-!
# The ideal process for tree ceremonies

All honest operators keep the dealer's tree or all abort. The simulator receives only that tree,
as in Goldwasser and Lindell, Definition 3.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.SufCma (runIn)
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}

/-- The kept outputs with the tree `reference` at each honest operator that keeps an output. -/
def deliver (D : Coalition C) (reference : GenTree) (kept : C.Party → Option GenTree) :
    C.Party → Option GenTree := fun i =>
  if i ∈ D.1 then kept i else (kept i).map fun _ => reference

section Delivery

variable {m : Type → Type} [Monad m] (Ro : Roles hs m)
  (hash : Hash C (OracleComp (unifSpec + hs))) (circuits : RowCircuits) (settings : Settings)
  (D : Coalition C) (ceremonies : ℕ)
  (program : ℕ → Tree → OracleComp (unifSpec + hs) (C.Party → PartyM hs C E RealSpec GenTree))
  (monitor : (C.Party → Option (Tsig.Keys C)) → Tree → (C.Party → Option GenTree) →
    OracleComp (unifSpec + hs) Bool)

/-- One ceremony of `tree`, after which each honest operator that keeps an output keeps the tree
`dealerTree` on the held seeds in its place. -/
def deliveredRequest {α : Type} (A : NetAdversary hs C E) (tree : Tree) :
    StateT (CeremonyState C A.State α) m (C.Party → Option GenTree) := do
  let s ← get
  let kept ← ceremonyRequest Ro hash circuits settings D ceremonies program monitor A tree
  if s.held.kept.length < ceremonies then
    let reference ← StateT.lift (Ro.honest
      (dealerTree hash.toHash (gameParam D s.held.keys) (gameSeeds D s.held.keys) tree))
    let delivered := deliver D reference kept
    modify fun s' => { s' with held := ⟨s'.held.keys, (tree, delivered) :: s'.held.kept.tail⟩ }
    pure delivered
  else pure kept

/-- The oracles of `main` with the delivery of the tree of the dealer after each ceremony. -/
def deliveredImpl {X : AuxOracle hs C} (A : CeremonyAdversary hs C E X) :
    QueryImpl ((unifSpec + hs) + ((CeremonySpec C + X.spec) + StateSpec A.net.State))
        (StateT (CeremonyState C A.net.State X.State) m) := fun t =>
  match t with
  | .inr (.inl (.inl tree)) =>
      deliveredRequest Ro hash circuits settings D ceremonies program monitor A.net tree
  | t => ceremonyImpl Ro hash circuits settings D ceremonies program monitor A t

end Delivery

section Games

variable (hash : Hash C (OracleComp (unifSpec + hs))) [Field E] [Algebra Bit E] (K : Constants C E)
  (circuits : RowCircuits) (settings : Settings) (D : Coalition C) (ceremonies : ℕ)

/-- The ideal process of the ceremonies. After the real seed generation the dealer takes a fresh
seed for each term that the coalition lacks and a fresh pair key for each pair of two honest
operators. In each ceremony the simulator gets only the tree `dealerTree` of the dealer, and each
honest operator that keeps an output keeps that tree. `Aux` reads the keys of the dealer. -/
def idealCeremonyGame {X : AuxOracle hs C} (A : CeremonyAdversary hs C E X) :
    OracleComp (unifSpec + hs) Bool := do
  let (state, keys, ok) ← seedPhase hash D A.net
  let fresh ← liftComp (sampleSeeds (C := C)) (unifSpec + hs)
  let pairs ← liftComp (samplePairKeys (C := C)) (unifSpec + hs)
  let dealt : C.Party → Option (Tsig.Keys C) := fun i => (keys i).map (ThresholdLeanXmss.Mpc.hiddenKeys D fresh pairs i)
  (·.1) <$> (simulateQ (deliveredImpl publicRoles hash circuits settings D ceremonies
    (dealerCeremonyParties hash K circuits settings D
      (gameSeeds D (committed ok dealt)) (gameSeeds D (committed ok keys)) (committed ok keys))
    noBaseMonitor.tree A) A.main).run (ceremonySeedState D state dealt ok X.init)

end Games

section Claims

variable [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
variable (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E) (circuits : RowCircuits)
  (settings : Settings) (ceremonies : ℕ)

/-- The security error includes emulation of delivery and the probability of a wrong output or a
split in the real game. -/
def ceremonyIdealError (C : Committee) (E : Type) [Field E] [Fintype E] (circuits : RowCircuits)
    (settings : Settings) (ceremonies q : ℕ) : ℝ :=
  ceremonyEmulationError C E circuits settings ceremonies q +
    ceremonyCorrectnessError C E circuits settings ceremonies q

/-- **Ceremony security with hidden streams** bounds the difference between the real and ideal
games for a static coalition, an auxiliary oracle and a hash-bounded adversary. It adapts
unanimous abort without fairness from Goldwasser and Lindell, Definitions 3 and 7, to a game for
one key set. -/
def DkgSecurityHidden : Prop :=
  RowCircuitsCompute circuits (fixedHash C Th) → RowCircuitsBounded circuits →
    C.n ≤ 32 → 0 < settings.batchSize →
      ∀ (D : Coalition C) (X : AuxOracle HashSpec C) (A : CeremonyAdversary HashSpec C E X)
        (q : ℕ), CeremonyHashBounded circuits settings ceremonies A q →
          |streamAccepts (baseCache Th)
              (ceremonyGame (hiddenHash (romHash C aes) D) K circuits settings D ceremonies
                A.liftStreams) -
            streamAccepts (baseCache Th)
              (idealCeremonyGame (hiddenHash (romHash C aes) D) K circuits settings D ceremonies
                A.liftStreams)| ≤
            ceremonyIdealError C E circuits settings ceremonies q

end Claims

end ThresholdLeanXmss.Dkg.TreeGeneration
