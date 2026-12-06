module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.CheckSlice

/-!
# The lifted tuples at the start of the check in an honest run

With no split and no additive error, the lifted tuples of the operators are replicated sharings
`LX`, `LY`, `LZ` with `LZ = LX · LY` at each position.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open Finset

attribute [local instance] Classical.propDecidable

variable {C : Committee} {E P : Type}

private theorem getD_append_of_lt {β : Type} (l l' : List β) (d : β) (n : ℕ) (h : n < l.length) :
    (l ++ l').getD n d = l.getD n d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

private theorem getD_append_of_le {β : Type} (l l' : List β) (d : β) (n : ℕ) (h : l.length ≤ n) :
    (l ++ l').getD n d = l'.getD (n - l.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

section Lifted

variable [Field E] [Algebra Bit E]

private theorem liftedPart_cons (τ : Tuple C) (Ts : List (Tuple C)) (part : Tuple C → Shares C Bit)
    (T : C.Term) (k : ℕ) :
    liftedPart (E := E) (τ :: Ts) part T k =
      if k < τ.count then algebraMap Bit E (part τ T k) else liftedPart Ts part T
          (k - τ.count) := by
  unfold liftedPart
  rw [List.flatMap_cons]
  split_ifs with hk
  · rw [getD_append_of_lt _ _ _ _ (by simp [vector]; exact hk)]
    simp [vector, List.getD_eq_getElem?_getD, hk]
  · rw [getD_append_of_le _ _ _ _ (by simp [vector]; omega)]
    simp [vector]

/-- Two lists of tuples with the same counts and the same part at `T` lift to one vector at `T`. -/
private theorem liftedPart_forall₂ (part : Tuple C → Shares C Bit) (T : C.Term) :
    ∀ {vs Ts : List (Tuple C)},
      List.Forall₂ (fun a b => a.count = b.count ∧ part a T = part b T) vs Ts →
      liftedPart (E := E) vs part T = liftedPart Ts part T
  | _, _, .nil => rfl
  | _, _, .cons h rest => by
    funext k
    simp only [liftedPart_cons, h.1, h.2, liftedPart_forall₂ part T rest]

/-- Tuples of products lift to vectors whose shared values multiply. -/
private theorem liftedPart_product : ∀ (Ts : List (Tuple C)),
    (∀ τ ∈ Ts, ∀ g < τ.count, ∑ T, τ.z T g = (∑ T, τ.x T g) * ∑ T, τ.y T g) → ∀ k,
    ∑ T, liftedPart (E := E) Ts (·.z) T k =
      (∑ T, liftedPart (E := E) Ts (·.x) T k) * ∑ T, liftedPart (E := E) Ts (·.y) T k
  | [], _, k => by simp [liftedPart]
  | τ :: Ts, hp, k => by
    by_cases hk : k < τ.count
    · simp only [liftedPart_cons, hk, ite_true]
      rw [← map_sum, ← map_sum, ← map_sum, hp τ (List.mem_cons_self ..) k hk, map_mul]
    · simp only [liftedPart_cons, hk, ite_false]
      exact liftedPart_product Ts (fun τ' h => hp τ' (List.mem_cons_of_mem _ h)) _

end Lifted

section Owners

variable [Field E] [Algebra Bit E] (K : Constants C E)

/-- Each term of a tuple takes the copy held by its owner. -/
private def ownerTuples (e : C.Party → ExecState C P) (ref : List (Tuple C)) : List (Tuple C) :=
  ref.mapIdx fun m τ => ⟨fun T => ((e (K.owner T)).tuples.getD m τ).x T,
    fun T => ((e (K.owner T)).tuples.getD m τ).y T, fun T => ((e (K.owner T)).tuples.getD m τ).z T,
    τ.count, τ.mode⟩

include K in
/-- With no split and no additive error, the lifted tuples are replicated sharings of positions
with `LZ = LX · LY`. -/
private theorem lifted_facts (e : C.Party → ExecState C P) (i₀ : C.Party)
    (counts : ∀ i, (e i).tuples.map (·.count) = (e i₀).tuples.map (·.count))
    (nosplit : ∀ T i k, i ∈ C.holders T → k ∈ C.holders T → SameAt T (e i) (e k))
    (noDev : ∀ m g, deviation noCoalition (fun i => some (e i)) m g = 0) :
    ∃ LX LY LZ : Shares C E,
      (∀ i T, i ∈ C.holders T → liftedPart (E := E) (e i).tuples (·.x) T = LX T ∧
        liftedPart (E := E) (e i).tuples (·.y) T = LY T ∧
          liftedPart (E := E) (e i).tuples (·.z) T = LZ T) ∧
      ∀ k, ∑ T, LZ T k = (∑ T, LX T k) * ∑ T, LY T k := by
  set M := ownerTuples K e (e i₀).tuples with hM
  have len : ∀ i, (e i).tuples.length = (e i₀).tuples.length := fun i => by
    simpa using congrArg List.length (counts i)
  have cnt : ∀ i m (h : m < (e i).tuples.length) (h0 : m < (e i₀).tuples.length),
      ((e i).tuples[m]).count = ((e i₀).tuples[m]).count := by
    intro i m h h0
    have := congrArg (·[m]?) (counts i)
    simpa [List.getElem?_map, h, h0] using this
  have Mlen : M.length = (e i₀).tuples.length := by simp [hM, ownerTuples]
  have same : ∀ i T, i ∈ C.holders T → ∀ m (h : m < (e i).tuples.length)
      (h' : m < (e (K.owner T)).tuples.length),
      ((e i).tuples[m]).x T = ((e (K.owner T)).tuples[m]).x T ∧
        ((e i).tuples[m]).y T = ((e (K.owner T)).tuples[m]).y T ∧
          ((e i).tuples[m]).z T = ((e (K.owner T)).tuples[m]).z T := by
    intro i T hi m h h'
    simpa using (nosplit T i (K.owner T) hi (K.owner_held T)).2.1.get h h'
  have Mget : ∀ m (h : m < M.length) T,
      (M[m]).count = ((e i₀).tuples[m]'(Mlen ▸ h)).count ∧
      (M[m]).x T = ((e (K.owner T)).tuples[m]'(by rw [len]; exact Mlen ▸ h)).x T ∧
      (M[m]).y T = ((e (K.owner T)).tuples[m]'(by rw [len]; exact Mlen ▸ h)).y T ∧
      (M[m]).z T = ((e (K.owner T)).tuples[m]'(by rw [len]; exact Mlen ▸ h)).z T := by
    intro m h T
    have hm : m < (e (K.owner T)).tuples.length := by rw [len]; exact Mlen ▸ h
    simp [hM, ownerTuples, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm]
  have toM : ∀ i T, i ∈ C.holders T → List.Forall₂ (fun a b : Tuple C => a.count = b.count ∧
      a.x T = b.x T ∧ a.y T = b.y T ∧ a.z T = b.z T) (e i).tuples M := by
    intro i T hi
    refine List.forall₂_of_length_eq_of_get (by rw [len, Mlen]) fun m h1 h2 => ?_
    have h0 : m < (e i₀).tuples.length := Mlen ▸ h2
    have hT : m < (e (K.owner T)).tuples.length := by rw [len]; exact h0
    obtain ⟨c0, x0, y0, z0⟩ := Mget m h2 T
    obtain ⟨xs, ys, zs⟩ := same i T hi m h1 hT
    simp only [List.get_eq_getElem]
    exact ⟨(cnt i m h1 h0).trans c0.symm, xs.trans x0.symm, ys.trans y0.symm, zs.trans z0.symm⟩
  refine ⟨fun T => liftedPart M (·.x) T, fun T => liftedPart M (·.y) T,
    fun T => liftedPart M (·.z) T, fun i T hi => ⟨?_, ?_, ?_⟩, liftedPart_product M ?_⟩
  · exact liftedPart_forall₂ _ T ((toM i T hi).imp fun _ _ h => ⟨h.1, h.2.1⟩)
  · exact liftedPart_forall₂ _ T ((toM i T hi).imp fun _ _ h => ⟨h.1, h.2.2.1⟩)
  · exact liftedPart_forall₂ _ T ((toM i T hi).imp fun _ _ h => ⟨h.1, h.2.2.2⟩)
  · intro τ hτ g _
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hτ
    have h0 : m < (e i₀).tuples.length := Mlen ▸ hm
    have tot : ∀ (f : Tuple C → C.Term → Bit),
        (∀ T s (hs : s ∈ C.holders T) (h1 : m < (e s).tuples.length)
          (h2 : m < (e (K.owner T)).tuples.length),
          f ((e s).tuples[m]) T = f ((e (K.owner T)).tuples[m]) T) →
        total noCoalition (fun i => some (e i)) (fun a T => ((a.tuples[m]?).map (f · T)).getD 0) =
          ∑ T, f ((e (K.owner T)).tuples[m]'(by rw [len]; exact h0)) T := by
      intro f hf
      unfold total
      refine Finset.sum_congr rfl fun T _ => ?_
      obtain ⟨s, hs⟩ := supplier_some (noCoalition (C := C)) T
      have h1 : m < (e s).tuples.length := by rw [len]; exact h0
      simp only [hs, Option.bind_some, Option.map_some, Option.getD_some,
        List.getElem?_eq_getElem h1, Option.map_some]
      exact hf T s (supplier_holds hs) h1 _
    have zs := tot (fun τ T => τ.z T g) fun T s hs h1 h2 => congrFun (same s T hs m h1 h2).2.2 g
    have xs := tot (fun τ T => τ.x T g) fun T s hs h1 h2 => congrFun (same s T hs m h1 h2).1 g
    have ys := tot (fun τ T => τ.y T g) fun T s hs h1 h2 => congrFun (same s T hs m h1 h2).2.1 g
    have dev := noDev m g
    unfold deviation at dev
    rw [zs, xs, ys] at dev
    have mz : ∑ T, (M[m]).z T g = ∑ T, ((e (K.owner T)).tuples[m]'(by rw [len]; exact h0)).z T g :=
      Finset.sum_congr rfl fun T _ => by rw [(Mget m hm T).2.2.2]
    have mx : ∑ T, (M[m]).x T g = ∑ T, ((e (K.owner T)).tuples[m]'(by rw [len]; exact h0)).x T g :=
      Finset.sum_congr rfl fun T _ => by rw [(Mget m hm T).2.1]
    have my : ∑ T, (M[m]).y T g = ∑ T, ((e (K.owner T)).tuples[m]'(by rw [len]; exact h0)).y T g :=
      Finset.sum_congr rfl fun T _ => by rw [(Mget m hm T).2.2.1]
    rw [mz, mx, my]
    exact (eq_neg_of_add_eq_zero_left dev).trans (CharTwo.neg_eq _)

end Owners

section Start

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
  (real : Hash C (OracleComp (unifSpec + hs))) [Field E] [Algebra Bit E] (K : Constants C E)
  (N : ℕ)

/-- A clean cut with the completeness invariant and all operators live gives `SliceClean` at the
first slice step for the entries after a first coin `τ` that passed its test. -/
theorem sliceClean_start [CharP E 2] (R : Run C P) (empty : R.D = noCoalition) (pre : Program P)
    {σ : Type} (c : Cut C P (World hs C) σ) (inv : R.CompleteInv real σ pre c)
    (e : C.Party → ExecState C P) (hc : ∀ i, c.1.2 i = some (e i)) (clean : Clean R.D c.1.2)
    (τ : List E) (test : ∀ b < sliceBits, τ.getD b 0 ≠ 0) :
    SliceClean K N R.dealing.seed R.dealing.pair τ (R.label pre + 1) 0
      (fun i => (e i, τ, sliceInit K N (e i) τ,
        ({ (e i).run with label := (e i).run.label + 1 } : RunState C))) := by
  obtain ⟨-, s, -, sched, -⟩ := inv
  have hst : c.1.2 = fun i => some (e i) := funext hc
  have i₀ : C.Party := ⟨0, by have := C.one_le_t; simp only [Committee.n]; omega⟩
  have counts : ∀ i, (e i).tuples.map (·.count) = (e i₀).tuples.map (·.count) := fun i =>
    ((sched i (e i) (hc i)).2.2.2.2.1).trans ((sched i₀ (e i₀) (hc i₀)).2.2.2.2.1).symm
  have nosplit : ∀ T i k, i ∈ C.holders T → k ∈ C.holders T → SameAt T (e i) (e k) :=
    fun T i k hi hk => clean.2.2.1 i k (e i) (e k) (hc i) (hc k) T hi hk
  have noDev : ∀ m g, deviation noCoalition (fun i => some (e i)) m g = 0 := fun m g => by
    rw [← hst, ← empty]
    exact clean.2.2.2 m g
  obtain ⟨LX, LY, LZ, hag, hprod⟩ := lifted_facts K e i₀ counts nosplit noDev
  exact sliceInit_clean K N R.dealing.seed R.dealing.pair τ (R.label pre) e
    (fun i => (sched i (e i) (hc i)).1) (fun i => (sched i (e i) (hc i)).2.2.2.2.2.2.2.1)
    (fun T i k hi hk => (nosplit T i k hi hk).2.2.2) LX LY LZ hag hprod test

end Start

end ThresholdLeanXmss.Mpc
