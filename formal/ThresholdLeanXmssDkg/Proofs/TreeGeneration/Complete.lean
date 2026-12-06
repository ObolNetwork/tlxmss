module

public import ThresholdLeanXmssDkg.Proofs.Mpc.HonestExecution.CompleteFront
public import ThresholdLeanXmssDkg.Proofs.TreeGeneration.Statements

/-!
# Clear evaluation preserves success

From any state without an abort, the batches of tree generation and the final public step
preserve that condition for every hash and choice of seeds.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}

/-! ## The clear evaluation of `treeGen` -/

section Clear

variable {κ : Type} {hs' : OracleSpec κ} {P : Type}

/-- A program with no public step and then one public step that never fails has a clear
evaluation that never fails. -/
private theorem clearFrom_append_public_not_failed (hash : Tsig.Hash C (OracleComp (unifSpec + hs')))
    (seeds : C.Term → Seed) (second : Option (C.Term → Seed)) (p : Program P)
    (hp : ∀ i ∈ p, ∀ step, i ≠ .public step) (step : P → OracleComp PublicSpec (Option P))
    (hstep : ∀ pub, ∀ r ∈ support (simulateQ (publicImpl hash) (step pub)), r.isSome)
    (st : ClearState P) (hst : st.failed = false) :
    ∀ cs ∈ support ((p ++ [Instr.public step]).clearFrom hash seeds second st), cs.failed = false := by
  intro cs hcs
  simp only [Program.clearFrom, List.foldlM_append, List.foldlM_cons, List.foldlM_nil, bind_pure,
    support_bind, Set.mem_iUnion, exists_prop] at hcs
  obtain ⟨st', hst', hcs⟩ := hcs
  have failed' := clearFrom_not_failed hash seeds second p hp st hst st' hst'
  simp only [Instr.clearStep, failed', Bool.false_eq_true, ite_false, Instr.clear, bind_assoc,
    pure_bind, support_bind, Set.mem_iUnion, exists_prop] at hcs
  obtain ⟨r, hr, hcs⟩ := hcs
  obtain ⟨pub, rfl⟩ := Option.isSome_iff_exists.1 (hstep st'.pub r hr)
  simp only [Option.map_some, support_pure, Set.mem_singleton_iff] at hcs
  rw [hcs]

/-- The batches of `treeGen` have no public step. -/
private theorem ceremonyProgram_not_public (size : ℕ) (blocks : List (Block × (P → ℕ)))
    (store : List (List Bit) → P → P) :
    ∀ i ∈ ceremonyProgram size blocks store, ∀ step, i ≠ .public step := by
  intro i hi step rfl
  simp [ceremonyProgram, batchProgram] at hi

/-- The clear evaluation of `treeGen` never fails, for each hash, seeds and start with no abort. -/
theorem treeGen_clearFrom_not_failed (hash : Tsig.Hash C (OracleComp (unifSpec + hs')))
    (seeds : C.Term → Seed) (second : Option (C.Term → Seed)) (circuits : RowCircuits) (size : ℕ)
    (publicParam : PublicParam) (tree : Tree) (count : ℕ) (st : ClearState GenPub)
    (hst : st.failed = false) :
    ∀ cs ∈ support ((treeGen (C := C) circuits size publicParam tree count).clearFrom hash seeds
      second st), cs.failed = false := by
  refine clearFrom_append_public_not_failed hash seeds second _
    (ceremonyProgram_not_public size _ _) _ (fun pub r hr => ?_) st hst
  simp only [simulateQ_bind, simulateQ_pure, support_bind, support_pure, Set.mem_iUnion,
    Set.mem_singleton_iff, exists_prop] at hr
  obtain ⟨_, -, rfl⟩ := hr
  rfl

end Clear

end ThresholdLeanXmss.Dkg.TreeGeneration
