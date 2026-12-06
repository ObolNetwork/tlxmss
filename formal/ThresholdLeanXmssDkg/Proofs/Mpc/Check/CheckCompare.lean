module

public import ThresholdLeanXmssDkg.Proofs.Mpc.HonestExecution.CompleteBack

/-!
# Messages for the early view comparison

Operators compare the weighted views of their common terms in the first slice reshare, following
the early comparison of BGIN20.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ThresholdLeanXmss.Mpc (Transports)
open OracleComp OracleSpec ENNReal

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
  {C : Committee} {E : Type} {P : Type}
  (real : Hash C (OracleComp (unifSpec + hs))) [Field E] [Algebra Bit E] (K : Constants C E)

/-- The messages of the comparison at an entry of a slice cut. -/
def compareOutAt (N : ℕ) (e : SliceEntry C P E) : Mail C E :=
  compareOut e.1.ctx (viewWeights N e.2.1) e.2.2.2.history

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
/-- The element of a message of the comparison at a term that both operators hold. -/
theorem compareOut_elementAt [Field E] [Algebra Bit E] {ctx : Context C} {d : ℕ} (r : Fin d → E)
    (h : C.Term → List Bit) {i : C.Party} {T : C.Term} (ne : ctx.self ≠ i)
    (memI : i ∈ C.holders T) (memJ : ctx.self ∈ C.holders T) :
    Msg.elementAt (compareOut ctx r h i)
      ((C.terms.filter fun T' => i ∈ C.holders T' ∧ ctx.self ∈ C.holders T').idxOf T) =
      viewValue r (h T) := by
  unfold compareOut
  simp only [Ne.symm ne, ↓reduceIte, Msg.elementAt]
  have list : (C.terms.filter fun T' => ctx.self ∈ C.holders T' ∧ i ∈ C.holders T') =
      C.terms.filter fun T' => i ∈ C.holders T' ∧ ctx.self ∈ C.holders T' := by
    congr 1
    funext T'
    exact decide_eq_decide.2 and_comm
  rw [list]
  have mem : T ∈ C.terms.filter fun T' => i ∈ C.holders T' ∧ ctx.self ∈ C.holders T' :=
    List.mem_filter.2 ⟨by simp [Committee.terms], by simp [memI, memJ]⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem mem)]
  simp [List.getElem_idxOf]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
/-- A sub-cut with each honest operator live is the cut, when the cut has no corrupt entry. -/
theorem entries_eq_of_sub {ρ : Type} (D : Coalition C) (st st' : C.Party → Option ρ)
    (corrupt : ∀ i ∈ D.1, st i = none) (sub : ∀ i e, st' i = some e → st i = some e)
    (all : ∀ i, i ∉ D.1 → (st' i).isSome) : st' = st := by
  funext i
  by_cases hi : i ∈ D.1
  · rw [corrupt i hi]
    cases h : st' i with
    | none => rfl
    | some e => exact absurd (sub i e h) (by rw [corrupt i hi]; simp)
  · obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (all i hi)
    rw [he, sub i e he]

section Restrict

variable {σ : Type} (R : Run C P) (pre : Program P) (s : Sym)

omit [Field E] [Algebra Bit E] in
/-- A cut of the check has no corrupt entry. -/
theorem checkFrame_corrupt {ρ : Type} {st : ρ → ExecState C P} {run : ρ → RunState C}
    {label bound : ℕ} {cL₀ cR₀ : Cut C P (World hs C) σ}
    {xL xR : (σ × (C.Party → Option ρ)) × World hs C}
    (fr : CheckFrame real R pre s st run label bound cL₀ cR₀ xL xR) :
    (∀ i ∈ R.D.1, xL.1.2 i = none) ∧ ∀ i ∈ R.D.1, xR.1.2 i = none := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · cases he : xL.1.2 i with
    | none => rfl
    | some e =>
      have := fr.stateL i e he
      rw [(fr.before.corrupt i hi).1] at this
      exact absurd this (by simp)
  · cases he : xR.1.2 i with
    | none => rfl
    | some e =>
      have := fr.stateR i e he
      rw [(fr.before.corrupt i hi).2] at this
      exact absurd this (by simp)

end Restrict

end ThresholdLeanXmss.Mpc
