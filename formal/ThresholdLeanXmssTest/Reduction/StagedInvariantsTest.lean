module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedReplay
public import ThresholdLeanXmssTest.Reduction.Checks

/-!
# Bad variants of `R` against the staged invariants

No proof imports this file.

- `badAskSign` asks `sign` with no kept answer. From a log with one `sign` at the leaf index, each run
  ends with a log that breaks the rule of use. `askSign` keeps the rule (`logInv_sign`).
- An alternative seed whose commitment differs from the commitment of `pk` does not verify. So a
  variant of `R` that saves such a seed breaks `AlternativeWins`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.StagedRunTest

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography EthLib.Cryptography.Xmss
open EthLib.Cryptography.HashSig (HashSpec ofOutputLanes)
open LeanXmssStaged (RequestA AnswerA PublicKeyA schemeA commitmentInput AdmissibleA)
open ThresholdLeanXmss.Reduction.StagedRun

variable {C : Committee}

attribute [local irreducible] MonadAttach.support

section SignTwice

/-- A `sign` with no cache. -/
def badAskSign (e : LeafIndex) : RM C (Option Signature) := do
  match (← get).bound e with
  | none => pure none
  | some m => pure (signatureOf (← requestA (.sign e m)))

/-- A second `sign` breaks `AdmissibleInvariant`. -/
theorem badAskSign_not_admissible (e : LeafIndex) (m : Message) (answer : Option AnswerA) (w : World C)
    (hlog : w.log = [⟨.sign e m, answer⟩]) (hbound : w.r.bound e = some m) (z : Option Signature × World C)
    (hz : z ∈ support (runW (badAskSign e) w)) : ¬AdmissibleA z.2.log := by
  unfold badAskSign at hz
  obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
  rw [mem_support_runW_get] at hy
  subst hy
  dsimp only at hz
  rw [hbound] at hz
  obtain ⟨⟨answer', w₁⟩, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
  obtain ⟨signer, cache, -, hw₁⟩ := (mem_support_runW_requestA _ w _).1 hy
  obtain rfl := eq_of_mem_support_runW_pure hz
  dsimp only at hw₁ ⊢
  rw [hw₁, hlog]
  exact Reduction.not_admissible_second_sign e m m answer answer'

end SignTwice

section WrongOpening

/-- An opening with another commitment does not verify. -/
theorem verify_opening_false (pk : PublicKeyA) (e : LeafIndex) (seed : Digest) (cache : HashSpec.QueryCache)
    (o : HashSpec.Range (commitmentInput pk.publicKey.publicParam e seed))
    (ho : cache (commitmentInput pk.publicKey.publicParam e seed) = some o)
    (hc : pk.commitments[e.toNat]? ≠ some (halfOf 0 (ofOutputLanes o))) (verified : Bool)
    (cache' : HashSpec.QueryCache)
    (h : (verified, cache') ∈ support ((simulateQ HashSpec.romImpl
      (schemeA.verify pk ⟨0, 0, 0, 0⟩ (.opening e seed))).run cache)) : verified = false := by
  have h' : (verified, cache') ∈ support ((simulateQ XmssSecurity.HashSpec.randomOracle
      (LeanXmssStaged.verifyA Unforgeability.H pk ⟨0, 0, 0, 0⟩ (.opening e seed))).run cache) := by
    rw [← LeanXmssStaged.run_romImpl_liftM]
    exact h
  simp only [LeanXmssStaged.verifyA, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    mem_support_bind_iff, mem_support_pure_iff] at h'
  obtain ⟨⟨c, c₁⟩, hc', h'⟩ := h'
  obtain ⟨o', ho', hcv⟩ := LeanXmssStaged.mem_support_commitment _ _ _ cache _ hc'
  have hle := LeanXmssStaged.le_of_mem_support_randomOracle _ hc'
  rw [hle ho, Option.some.injEq] at ho'
  subst ho'
  simp only [Prod.mk.injEq] at h'
  rw [h'.1]
  simp only at hcv
  simpa [hcv] using hc

end WrongOpening

end ThresholdLeanXmss.Reduction.StagedRunTest
