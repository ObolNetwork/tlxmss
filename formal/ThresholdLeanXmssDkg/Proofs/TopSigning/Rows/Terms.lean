module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Rows.Pad

/-!
# Term calls on matched cells

A PRF call reads the matched cell of a placeholder or makes a byte call for an ordinary key.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open EthLib.Base (listEquivByteArray)
open OracleComp OracleSpec MeasureTheory
open ThresholdLeanXmss.Tprf (lowHalf)

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} (D : Coalition C) (u : {n : KeyName C // Hidden D n} → Seed)
  (enc : TopX C D → HashInput)

/-- **A PRF cell** selects the matched cell of a placeholder seed or the byte input for another
seed. -/
def prfCell (seed : Seed) (x : Tsig.Point) : HashInput ⊕ {x : TopX C D // TopMatched D x} :=
  match topPlaceName D u seed with
  | some n => if h : TopMatched D (n, .inl x) then .inr ⟨(n, .inl x), h⟩ else .inl (enc (n, .inl x))
  | none => .inl (listEquivByteArray.symm (Tsig.prfInput seed x))

/-- A named PRF call restricted to matched cells reads the corresponding PRF cell. -/
theorem namedOver_prf_restrict (seed : Seed) (x : Tsig.Point) :
    simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl ((namedOver D u).prf seed x)) =
      cellCall _ (prfCell D u enc seed x) := by
  change simulateQ _ (simulateQ deriveOverImpl (simulateQ deriveBackImpl ((namedTsig D u).prf seed x))) = _
  cases h : topPlaceName D u seed with
  | none =>
    have e : (namedTsig D u).prf seed x =
        simulateQ (liftDerive (X := TopX C D)) ((Tsig.romHash C).prf seed x) := by
      simp only [namedTsig, h]
      rfl
    rw [e]
    simp only [Tsig.romHash, Tsig.Hash.ofBytes, prfCell, h, cellCall]
    rfl
  | some n =>
    have e : (namedTsig D u).prf seed x =
        lowHalf <$> (liftM ((DeriveSpec (TopX C D)).query (.inr (n, .inl x))) : OracleComp _ HashOutput) := by
      simp only [namedTsig, h, hiddenBytes]
      rfl
    rw [e]
    simp only [prfCell, simulateQ_map, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      simulateQ_HasQuery_query, deriveBackImpl, deriveOverImpl]
    by_cases hm : TopMatched D (n, .inl x)
    · simp only [deriveRestrictImpl, hm, dite_true, cellCall, HasQuery.instOfMonadLift_query, h]
    · simp only [deriveRestrictImpl, hm, dite_false, cellCall, HasQuery.instOfMonadLift_query, h]

/-- A simulation of a list map is the list map of the simulations. -/
theorem simulateQ_listMapM {ι κ : Type} {spec : OracleSpec ι} {spec' : OracleSpec κ}
    (impl : QueryImpl spec (OracleComp spec')) {α β : Type} (f : α → OracleComp spec β) :
    ∀ l : List α, simulateQ impl (l.mapM f) = l.mapM fun a => simulateQ impl (f a)
  | [] => by simp
  | a :: l => by simp only [List.mapM_cons, simulateQ_bind, simulateQ_pure, simulateQ_listMapM impl f l]

/-- Mapping a list before a monadic traversal is equivalent to composing the two functions. -/
theorem listMapM_map {m : Type → Type} [Monad m] [LawfulMonad m] {α β γ : Type} (g : α → β) (f : β → m γ) :
    ∀ l : List α, (l.map g).mapM f = l.mapM fun a => f (g a)
  | [] => rfl
  | a :: l => by simp only [List.map_cons, List.mapM_cons, listMapM_map g f l]

/-- **`F` on the matched cells** is the sum of the term calls of the PRF calls. -/
theorem namedOver_F_restrict (seeds : C.Term → Seed) (x : Tsig.Point) :
    simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl (Tsig.F (namedOver D u) seeds x)) =
      (C.terms.map fun T => prfCell D u enc (seeds T) x).mapM (cellCall _) >>= fun ts =>
        pure (ts.foldl Tsig.xor ⟨0, 0⟩) := by
  simp only [Tsig.F, simulateQ_bind, simulateQ_pure, simulateQ_listMapM, namedOver_prf_restrict, listMapM_map]

/-- The matched PRF cell of a hidden term at a point. -/
def termCell (T : C.Term) (hT : Hidden D (.term T)) (x : Tsig.Point) : {x : TopX C D // TopMatched D x} :=
  ⟨(⟨.term T, hT⟩, .inl x), trivial⟩

variable {D u enc}

/-- An injective table recovers the hidden name of each placeholder. -/
theorem topPlaceName_place (hu : Function.Injective u) (n : {n : KeyName C // Hidden D n}) :
    topPlaceName D u (u n) = some n := by
  have hex : ∃ m, u m = u n := ⟨n, rfl⟩
  unfold topPlaceName
  simp only [hex, ↓reduceDIte]
  exact congrArg some (hu hex.choose_spec)

/-- A seed outside the placeholder table has no hidden name. -/
theorem topPlaceName_none {seed : Seed} (h : ¬ ∃ n, u n = seed) : topPlaceName D u seed = none := by
  unfold topPlaceName
  simp [h]

/-- The PRF cell of a hidden term on the merged keys of placeholders is its matched cell. -/
theorem prfCell_hidden {w : SeedPriv C} (hu : TopPlaceholders D w u) (T : C.Term) (hT : Hidden D (.term T))
    (x : Tsig.Point) :
    prfCell D u enc ((mergePriv D w (placePriv D u)).term T) x = .inr (termCell D T hT x) := by
  have e : (mergePriv D w (placePriv D u)).term T = u ⟨.term T, hT⟩ := by
    simp only [mergePriv, placePriv, hT, ↓reduceIte, ↓reduceDIte]
  rw [e]
  simp only [prfCell, topPlaceName_place hu.1]
  have hm : TopMatched D (⟨.term T, hT⟩, .inl x) := trivial
  simp only [hm, dite_true]
  rfl

/-- The PRF cell of an open term on the merged keys is the byte call at its key cell. -/
theorem prfCell_open {w : SeedPriv C} (hu : TopPlaceholders D w u) (T : C.Term) (hT : ¬ Hidden D (.term T))
    (x : Tsig.Point) :
    prfCell D u enc ((mergePriv D w (placePriv D u)).term T) x = .inl (keyCell (C := C) (w.term T) (.inl x)) ∧
      w.term T ∈ openValues D w := by
  have e : (mergePriv D w (placePriv D u)).term T = w.term T := by
    simp only [mergePriv, hT, ↓reduceIte]
  have ho : w.term T ∈ openValues D w := ⟨.term T, by simp, hT, rfl⟩
  have hnone : topPlaceName D u (w.term T) = none :=
    topPlaceName_none fun ⟨n, hn⟩ => hu.2.1 n (by rw [hn]; exact ho)
  refine ⟨?_, ho⟩
  rw [e]
  simp only [prfCell, hnone]
  rfl

/-- **The one-time pad of `F` on the merged keys of placeholders.** In the ideal world on the
matched cells, `F` at a point with the fresh cell of one hidden term, before a run that never calls
a PRF cell of a hidden term at that point, has the law of a uniform low half, for the law of the
output and of the log. -/
theorem namedOver_F_pad (hn : C.n ≤ 32) {w : SeedPriv C} (hu : TopPlaceholders D w u) (x : Tsig.Point)
    (T₀ : C.Term) (hT₀ : Hidden D (.term T₀)) {α : Type}
    (k : Digest → OracleComp (DeriveSpec {x : TopX C D // TopMatched D x}) α)
    (hk : ∀ T hT d, IsQueryBoundP (k d) (fun t => t = .inr (termCell D T hT x)) 0)
    (s : DeriveState {x : TopX C D // TopMatched D x}) (hs : s.table (termCell D T₀ hT₀ x) = none) :
    (fun w => (w.1, w.2.log)) <$> (simulateQ (deriveIdealImpl (topDset D w))
        (simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl
          (Tsig.F (namedOver D u) (mergePriv D w (placePriv D u)).term x)) >>= k)).run s =ᵈ
      (fun w => (w.1, w.2.log)) <$> (simulateQ (deriveIdealImpl (topDset D w))
        ((liftM ($ᵗ HashOutput : ProbComp HashOutput) : OracleComp _ HashOutput) >>= fun r =>
          k (lowHalf r))).run s := by
  set f := fun T => prfCell D u enc ((mergePriv D w (placePriv D u)).term T) x with hf
  have hcell : ∀ T, f T = .inr (termCell D T₀ hT₀ x) ↔ T = T₀ := by
    intro T
    by_cases hT : Hidden D (.term T)
    · simp only [hf, prfCell_hidden hu T hT x, Sum.inr.injEq, termCell]
      constructor
      · intro h
        have h' := congrArg (fun z : {x : TopX C D // TopMatched D x} => z.1.1.1) h
        simp only [KeyName.term.injEq] at h'
        exact h'
      · rintro rfl
        rfl
    · simp only [hf, (prfCell_open hu T hT x).1, reduceCtorEq, false_iff]
      rintro rfl
      exact hT hT₀
  have hb : ∀ b, .inl b ∈ C.terms.map f → b ∉ topDset D w := by
    intro b hb
    obtain ⟨T, -, hTb⟩ := List.mem_map.1 hb
    by_cases hT : Hidden D (.term T)
    · simp [hf, prfCell_hidden hu T hT x] at hTb
    · simp only [hf, (prfCell_open hu T hT x).1, Sum.inl.injEq] at hTb
      rw [← hTb]
      exact keyCell_not_mem_topDset D w hn (prfCell_open (enc := enc) hu T hT x).2 _
  have hk' : ∀ y, .inr y ∈ C.terms.map f → ∀ d, IsQueryBoundP (k d) (fun t => t = .inr y) 0 := by
    intro y hy d
    obtain ⟨T, -, hTy⟩ := List.mem_map.1 hy
    by_cases hT : Hidden D (.term T)
    · simp only [hf, prfCell_hidden hu T hT x, Sum.inr.injEq] at hTy
      rw [← hTy]
      exact hk T hT d
    · simp [hf, (prfCell_open hu T hT x).1] at hTy
  rw [namedOver_F_restrict, bind_assoc]
  simp only [pure_bind]
  refine deriveIdeal_terms_pad (termCell D T₀ hT₀ x) k _ ?_ hb hk' ⟨0, 0⟩ s hs
  unfold List.count
  rw [List.countP_map, List.countP_congr (q := fun T => T == T₀) fun T _ => by simp [hcell T, Subtype.ext_iff]]
  exact List.count_eq_one_of_mem (Finset.nodup_toList _) (Finset.mem_toList.mpr (Finset.mem_univ _))

end ThresholdLeanXmss.Dkg.TreeGeneration
