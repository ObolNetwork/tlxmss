module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedShareCommon

/-!
# The facts of the staged side over a step

`innerStep` proves `InnerStep (hopInduction C)`, the step of `Inner` and of the invariant of the
pending-query induction over one query of the adversary. `exposedReadStep` proves
`ExposedReadStep (hopInduction C)`, the same step over an exposed read.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.StagedCoupling.InnerProof

open OracleComp OracleSpec
open EthLib.Cryptography EthLib.Cryptography.Xmss
open EthLib.Cryptography.HashSig (HashSpec)
open LeanXmssStaged (PublicKeyA StateA)
open ThresholdLeanXmss.Tprf ThresholdLeanXmss.Reduction.StagedRun
open ThresholdLeanXmss.Reduction.StagedCoupling.RunCommon ThresholdLeanXmss.Reduction.StagedCoupling.ShareCommon
open ThresholdLeanXmss.Reduction.ExposureProof (withBit)
open Tsig (Point)

variable {C : Committee}

-- A hypothesis `z ∈ support prog` used as a term makes Lean unfold the whole program otherwise.
attribute [local irreducible] MonadAttach.support

/-- The step of the facts of the staged side over one query. The proof moves the run under the
answers to the random oracle (`answersSupport`), then to the marked run (`runFrom_erases`). The
staged invariants and the saved searches (`findsObligations`) give the facts of `Inner`, and the
pending-query induction gives the invariant and the read content. -/
theorem innerStep : InnerStep (hopInduction C) := by
  intro answers pk t w hin hinv z hz
  obtain ⟨hrom, hagrees⟩ := rightRun_support _ w hin.agrees z hz
  obtain ⟨y, hy, -, hyz⟩ := marked_of_runW (ExposureProof.erases_handler pk t) w z hrom
  obtain ⟨hbit, hpost⟩ := (hopInduction C).query pk (withBit false w) t hinv rfl y hy
  rw [hbit] at hyz
  rw [← hyz] at hpost
  exact ⟨inner_of_keeps (fun initial => keeps_handler (ReplayFailed.findsObligations pk initial) t) hin z hrom
    hagrees ((hopInduction C).content _ _ _ _ hpost), hpost⟩

/-- The step of the facts of the staged side over an exposed read, by the same proof. -/
theorem exposedReadStep : ExposedReadStep (hopInduction C) := by
  intro answers pk pending next w x hin hinv hx z hz
  obtain ⟨hrom, hagrees⟩ := rightRun_support _ w hin.agrees z hz
  obtain ⟨y, hy, -, hyz⟩ := marked_of_runW (erases_readF x) w z hrom
  obtain ⟨hbit, hpost⟩ := (hopInduction C).read pk pending next (withBit false w) x hinv rfl hx y hy
  rw [hbit] at hyz
  rw [← hyz] at hpost
  exact ⟨inner_of_keeps (fun initial => keeps_readF (ReplayFailed.findsObligations pk initial) x) hin z hrom
    hagrees ((hopInduction C).content _ _ _ _ hpost), hpost⟩

end ThresholdLeanXmss.Reduction.StagedCoupling.InnerProof
