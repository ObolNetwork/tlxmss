module

public import ThresholdLeanXmssDkg.Proofs.Dealer.OracleTables

/-!
# Honest key agreement from echo comparisons

The ideal phase with held keys agrees with the phase that compares inputs up to the echo error.
In the latter phase, a successful vote gives consistent honest keys.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS sampleSeeds samplePairKeys

variable {C : Committee} {E : Type}

/-- The error of the echo on the inputs is monotone in the count of the calls. -/
private theorem echoInputError_mono {Q q : ℕ} (hQ : Q ≤ q) : echoInputError C Q ≤ echoInputError C q := by
  unfold echoInputError
  gcongr

/-- The error of the echo on the inputs at the budget `q` is `seedEchoError`. -/
private theorem echoInputError_le_seedEchoError (q : ℕ) : echoInputError C q ≤ seedEchoError C q := by
  unfold echoInputError seedEchoError
  rw [show (2 : ℝ) ^ 257 = 2 ^ 256 * 2 from pow_succ 2 256]
  apply le_of_eq
  push_cast
  field_simp

section Echo

variable (aes : Aes) (Th : HashInput → HashOutput) (circuits : RowCircuits) (settings : Settings)
  (ceremonies : ℕ)

/-- **No result of the seed phase with the echo on the inputs has the seed phase event**. From
each world, each result of `inputPhase`, with the term values and pair keys written into
the held keys, has with the vote `true` one parameter, one value of each known term and
keys at each honest operator. -/
def InputPhaseAgrees : Prop :=
  ∀ (D : Coalition C) (net : NetAdversary HashSpec C E) (own : C.Party → Parts C)
    (c : C.Party → C.Party → Seed) (t : C.Term → Seed) (pr : C.Pair → Seed) (w : World HashSpec C),
    ∀ z ∈ support ((simulateQ worldImpl (inputPhase aes D net own c t)).run' w),
      ¬ SeedPhaseBad D (keysWith D t pr z)

/-- A result of a bind in the stream world comes from a result of its first part. -/
private theorem mem_support_run'_bind {α β : Type} {oa : OracleComp (unifSpec + StreamWorld HashSpec C) α}
    {f : α → OracleComp (unifSpec + StreamWorld HashSpec C) β} {w : World HashSpec C} {b : β}
    (h : b ∈ support ((simulateQ worldImpl (oa >>= f)).run' w)) :
    ∃ p ∈ support ((simulateQ worldImpl oa).run w),
      b ∈ support ((simulateQ worldImpl (f p.1)).run' p.2) := by
  rw [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind, support_bind] at h
  simp only [Set.mem_iUnion, exists_prop] at h
  obtain ⟨p, hp, hb⟩ := h
  exact ⟨p, hp, by rw [StateT.run'_eq]; exact hb⟩

/-- Agreement in the phase that compares echo inputs bounds disagreement in the ideal seed
phase. -/
theorem idealSeedPhaseAgrees_of_input (input : InputPhaseAgrees (C := C) (E := E) aes) :
    IdealSeedPhaseAgrees (C := C) (E := E) aes Th circuits settings ceremonies := by
  intro D A q hq
  obtain ⟨start, step, main, hsum, hstart, hstep, -⟩ := hq
  let k : (C.Party → Parts C) → (C.Party → C.Party → Seed) → (C.Term → Seed) → (C.Pair → Seed) →
      A.net.State × (C.Party → Option (Tsig.Keys C)) × Bool →
        OracleComp (unifSpec + StreamWorld HashSpec C) Bool :=
    fun _ _ t pr z => pure (decide (SeedPhaseBad D (keysWith D t pr z)))
  have echo := seedPhaseEchoInput_of_mid aes Th (seedPhaseEchoMid_of_bad aes Th
    (seedPhaseEchoBad aes Th)) D A.net start step hstart hstep k
  have hleft :
      (Pr{let z ← (simulateQ worldImpl (seedPhaseIdeal aes D A.net)).run' (baseCache Th, ∅)}[
        SeedPhaseBad D z]).toReal = streamAccepts (baseCache Th)
        (drawIdeal fun own c t pr => echoPhase aes D A.net own c t >>= k own c t pr) := by
    have eq : (drawIdeal fun own c t pr => echoPhase aes D A.net own c t >>= k own c t pr) =
        (fun z => decide (SeedPhaseBad D z)) <$> heldPhase aes D A.net := by
      unfold heldPhase drawIdeal
      simp only [map_bind, Functor.map_map, k, bind_pure_comp]
    rw [seedPhaseIdeal_eq_heldPhase aes D A.net, eq, streamAccepts_eq_world]
    simp only [simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map,
      decide_eq_true_eq]
  have hright : streamAccepts (baseCache Th)
      (drawIdeal fun own c t pr => inputPhase aes D A.net own c t >>= k own c t pr) = 0 := by
    rw [streamAccepts_eq_world, prEvent_eq_zero_of_forall_mem_support _ _ ?_, ENNReal.toReal_zero]
    intro b hb
    unfold drawIdeal at hb
    obtain ⟨p1, -, hb⟩ := mem_support_run'_bind hb
    obtain ⟨p2, -, hb⟩ := mem_support_run'_bind hb
    obtain ⟨p3, -, hb⟩ := mem_support_run'_bind hb
    obtain ⟨p4, -, hb⟩ := mem_support_run'_bind hb
    obtain ⟨p, hp, hb⟩ := mem_support_run'_bind hb
    simp only [k, simulateQ_pure, StateT.run'_eq, StateT.run_pure, map_pure, support_pure,
      Set.mem_singleton_iff] at hb
    subst hb
    have hz : p.1 ∈ support ((simulateQ worldImpl (inputPhase aes D A.net p1.1 p2.1 p3.1)).run'
        p4.2) := by
      rw [StateT.run'_eq, support_map]
      exact ⟨p, hp, rfl⟩
    simpa using input D A.net p1.1 p2.1 p3.1 p4.1 p4.2 p.1 hz
  have hr : setupRounds + 1 ≤ ceremonyRounds C circuits settings ceremonies := by
    unfold ceremonyRounds
    exact Nat.le_add_right _ _
  have hQ : start + (setupRounds + 1) * step ≤ q :=
    calc start + (setupRounds + 1) * step
        ≤ start + ceremonyRounds C circuits settings ceremonies * step + main := by
          have := Nat.mul_le_mul_right step hr
          omega
      _ ≤ q := hsum
  rw [hleft]
  rw [hright, sub_zero] at echo
  exact (le_of_abs_le echo).trans
    ((echoInputError_mono hQ).trans (echoInputError_le_seedEchoError q))

end Echo

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing
