module

public import ThresholdLeanXmssDkg.Proofs.Mpc.CeremonyGames.Statements
public import ThresholdLeanXmssDkg.Proofs.TreeGeneration.Game

/-!
# Emulation and error bounds for tree ceremonies

Goyal and Song's output simulator compares real and emulated ceremonies in the hidden stream
game. The auxiliary oracle represents other uses of the held state.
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

/-! ## The premises on the circuits and the fixed errors -/

/-- **Bounded row circuits** have nonempty outputs and bounded depth, gate counts and output
counts. -/
def RowCircuitsBounded (circuits : RowCircuits) : Prop :=
  ∀ publicParam kind, 0 < (circuits publicParam kind).outputs.length ∧
    (circuits publicParam kind).layers.length ≤ 2 ^ 32 ∧
    ((circuits publicParam kind).layers.map List.length).sum +
      (circuits publicParam kind).outputs.length ≤ 2 ^ 32

section Errors

variable (C) (E) [Field E] [Fintype E] (circuits : RowCircuits) (settings : Settings)
  (ceremonies : ℕ)

/-- The full tree program for a public parameter and tree index. -/
def genProgram (x : PublicParam × Option (Fin (2 ^ LAYER_HEIGHT))) : Program GenPub :=
  treeGen (C := C) circuits settings.batchSize x.1
    (match x.2 with
      | none => Tree.top
      | some b => Tree.bottom b) (2 ^ LAYER_HEIGHT)

/-- The fixed emulation error of one ceremony, at the worst parameter and tree. It is the sum of
the errors of the checks of `treeGen`, and it has no term in the hash calls. -/
def treeGenEmulationError : ℝ≥0∞ :=
  Finset.univ.sup fun x => Program.emulationError E (genProgram C circuits settings x)

/-- The batches of all ceremonies of one game, at most. -/
def ceremonyBatches : ℕ :=
  ceremonies * Finset.univ.sup fun x => (genProgram C circuits settings x).batches

/-- The copy collision bound counts the adversary's hash calls and all honest copy hashes in
openings across the game. -/
def ceremonyCopyError (q : ℕ) : ℝ :=
  ((q + ceremonyBatches C circuits settings ceremonies * termHashes C) ^ 2 : ℕ) / 2 ^ 256

/-- The fixed abort error of an honest ceremony of `tree`, at the worst parameter. -/
def treeGenAbortError (tree : Tree) : ℝ≥0∞ :=
  Finset.univ.sup fun publicParam : PublicParam => Program.abortError E
    (treeGen (C := C) circuits settings.batchSize publicParam tree (2 ^ LAYER_HEIGHT))

/-- The run error adds disagreement on honest keys after seed generation to the emulation error
of the admitted ceremonies. -/
def ceremonyRunsError (q : ℕ) : ℝ :=
  seedGenHashError C q + (ceremonies * treeGenEmulationError C E circuits settings).toReal

/-- The emulation error includes replacing the ceremony runs and replacing the seeds. -/
def ceremonyEmulationError (q : ℕ) : ℝ :=
  ceremonyRunsError C E circuits settings ceremonies q + seedSwapError C q

/-- The correctness error accounts for inconsistent seeds, an incorrect tuple or split view that
passes a check, and a collision of copy hashes. -/
def ceremonyCorrectnessError (q : ℕ) : ℝ :=
  seedGenHashError C q + (ceremonies * treeGenEmulationError C E circuits settings).toReal +
    ceremonyCopyError C circuits settings ceremonies q

/-- The fixed error of `dkgCompleteness` for one ceremony of `tree`. -/
def ceremonyAbortError (tree : Tree) : ℝ :=
  derivedKeyCollision C + (treeGenAbortError C E circuits settings tree).toReal

end Errors

/-! ## The claims -/

section Claims

variable [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
variable (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E) (circuits : RowCircuits)
  (settings : Settings) (ceremonies : ℕ)

/-- **Ceremony emulation** bounds the gap between real and emulated runs for a static coalition
and a hash-bounded adversary on the byte oracle with hidden streams. Both games use real seed
generation and votes. This adaptation of Goyal and Song, Theorem 2, with Canetti's environment
as an auxiliary oracle has no direct source. -/
def dkgEmulationHidden : Prop :=
  RowCircuitsBounded circuits → C.n ≤ 32 → 0 < settings.batchSize →
    ∀ (D : Coalition C) (X : AuxOracle HashSpec C) (A : CeremonyAdversary HashSpec C E X) (q : ℕ),
      CeremonyHashBounded circuits settings ceremonies A q →
        |streamAccepts (baseCache Th)
            (ceremonyGame (hiddenHash (romHash C aes) D) K circuits settings D ceremonies
              A.liftStreams) -
          streamAccepts (baseCache Th)
            (emulatedCeremonyGame (hiddenHash (romHash C aes) D) K circuits settings D ceremonies
              A.liftStreams)| ≤
          ceremonyEmulationError C E circuits settings ceremonies q

/-- The outputs of the honest run of one ceremony of `tree`. -/
def honestCeremonyOutputs (tree : Tree) : ProbComp (CeremonyOutputs C) :=
  runIn (lazyFrom (baseCache Th)) (honestCeremony (romHash C aes) K circuits settings tree)

/-- The outputs of the dealer and its tree `tree`. -/
def dealerCeremonyOutputs (tree : Tree) : ProbComp (CeremonyOutputs C) :=
  runIn (lazyFrom (baseCache Th)) (dealerCeremony (romHash C aes).toHash tree)

end Claims

end ThresholdLeanXmss.Dkg.TreeGeneration
