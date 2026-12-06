module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.Real

/-!
# The programmed seed phase in the stream world

The rest of the forgery game with the dealt dealer reads the table of the forger only through
`tableWorld`, which has no log (`run'_dealtTopRestTest_tableWorld`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS sampleSeeds samplePairKeys

variable {C : Committee} {E : Type}

section World

variable (aes : Aes) (Th : HashInput → HashOutput)

/-- **Programmed seed phase equivalence**. For each stream-world continuation, running the
programmed phase against the byte oracle from the table of `Th` gives the acceptance
probability of the real phase with the hidden hash. -/
def ProgrammedSeed.SeedPhaseProgrammedIsReal : Prop :=
  ∀ (D : Coalition C) (net : NetAdversary HashSpec C E)
    (rest : net.State × (C.Party → Option (Tsig.Keys C)) × Bool →
      OracleComp (unifSpec + StreamWorld HashSpec C) Bool),
    Pr{let b ← (simulateQ HashSpec.romImpl
          ((seedPhaseProgrammed aes D (liftNet net)).run ⟨∅, ∅, ∅, [], []⟩)).run (baseCache Th) >>=
        fun z => (simulateQ worldImpl (rest z.1.1)).run' (tableWorld z.2 z.1.2)}[b = true] =
      Pr{let b ← (simulateQ worldImpl
          ((seedPhase (hiddenHash (romHash C aes) D) D (liftNet net) :
            OracleComp (unifSpec + StreamWorld HashSpec C)
              (net.State × (C.Party → Option (Tsig.Keys C)) × Bool)) >>= rest)).run'
            (baseCache Th, ∅)}[b = true]

end World

section Game

variable [Field E] [Algebra Bit E]
variable (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E) (circuits : RowCircuits)
  (settings : Settings) (ceremonies : ℕ)

/-- `SeedPhaseIsProgrammed` from its form in the stream world. -/
theorem coupleProgrammedSeedPhaseIsProgrammed_of_world
    (h : ProgrammedSeed.SeedPhaseProgrammedIsReal aes Th (C := C) (E := E)) :
    SeedPhaseIsProgrammed aes Th K circuits settings ceremonies := by
  intro test htest D A
  refine (accepts_dealtTopGameWith aes Th K circuits settings ceremonies test htest D A _).trans ?_
  rw [streamAccepts_eq_world]
  refine (congrArg ENNReal.toReal
    (h D A.net (dealtStreamRestTest aes K circuits settings ceremonies test D A))).symm.trans ?_
  unfold accepts dealtTopGameProgrammed
  rw [runIn_lazyFrom_bind]
  have hk : ∀ (z : (A.net.State × (C.Party → Option (Tsig.Keys C)) × Bool) × TableState C)
      (cache : HashSpec.QueryCache),
      (simulateQ HashSpec.romImpl
          (dealtTopRestTest aes K circuits settings ceremonies test D A z.1 z.2)).run' cache =
        (simulateQ worldImpl (dealtStreamRestTest aes K circuits settings ceremonies test D A
          z.1)).run' (tableWorld cache z.2) := fun z cache =>
    run'_dealtTopRestTest_tableWorld aes K circuits settings ceremonies test htest D A z.1 z.2 cache
  refine congrArg ENNReal.toReal ?_
  refine congrArg (fun (m : ProbComp Bool) => Pr{let b ← m}[b = true]) ?_
  apply bind_congr
  intro z
  exact (hk (z.1.1, z.1.2) z.2).symm

end Game

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing
