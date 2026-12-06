module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Shares.Pads

/-!
# Uniformity of pads read from fresh mask cells

Pad cells have a message context distinct from bottom roots. Reading distinct fresh cells gives
the win and log law of independently sampled pads.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Dkg.TreeGeneration.TopParts

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec
open ThresholdLeanXmss.Tprf (lowHalf)

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

section World

variable {X : Type} [DecidableEq X] (Dset : Set HashInput) (enc : X → HashInput) (p : X → Prop)

/-- **Equal laws from one state** give one law of the result and of the log from the state `s`. -/
private def LawAt {α : Type} (oa ob : OracleComp (DeriveOverSpec X) α) (s : DeriveState {x // p x}) : Prop :=
  (fun w => (w.1, w.2.log)) <$> (world Dset enc p oa).run s =ᵈ
    (fun w => (w.1, w.2.log)) <$> (world Dset enc p ob).run s

variable {Dset enc p}

private theorem LawAt.trans {α : Type} {oa ob oc : OracleComp (DeriveOverSpec X) α} {s : DeriveState {x // p x}}
    (h : LawAt Dset enc p oa ob s) (h' : LawAt Dset enc p ob oc s) : LawAt Dset enc p oa oc s :=
  EvalDistEq.trans h h'

private theorem LawAt.of_eq {α : Type} {oa ob : OracleComp (DeriveOverSpec X) α} {s : DeriveState {x // p x}}
    (h : oa = ob) : LawAt Dset enc p oa ob s :=
  h ▸ EvalDistEq.rfl

private theorem lawAt_bind_right {α β : Type} (oa : OracleComp (DeriveOverSpec X) α)
    {f g : α → OracleComp (DeriveOverSpec X) β} (s : DeriveState {x // p x})
    (h : ∀ z ∈ support ((world Dset enc p oa).run s), LawAt Dset enc p (f z.1) (g z.1) z.2) :
    LawAt Dset enc p (oa >>= f) (oa >>= g) s := by
  unfold LawAt
  rw [world_run_bind, world_run_bind, map_bind, map_bind]
  exact EvalDistEq.bind_congr_of_support _ h

/-- Each result of a run of the world is a possible result of the computation. -/
private theorem mem_support_of_world {α : Type} (oa : OracleComp (DeriveOverSpec X) α) (s : DeriveState {x // p x})
    {z : α × DeriveState {x // p x}} (hz : z ∈ support ((world Dset enc p oa).run s)) : z.1 ∈ support oa := by
  have hsub := support_simulateQ_run'_subset (deriveIdealImpl Dset)
    (simulateQ (deriveRestrictImpl enc p) (simulateQ deriveOverImpl oa)) s
  have hsub' := support_simulateQ_subset (deriveRestrictImpl enc p) (simulateQ deriveOverImpl oa)
  have hsub'' := support_simulateQ_subset deriveOverImpl oa
  refine hsub'' (hsub' (hsub ?_))
  rw [StateT.run'_eq, support_map]
  exact ⟨z, hz, rfl⟩

end World

section Table

variable {Y : Type} [DecidableEq Y] {Dset : Set HashInput}

/-- A run that never calls the cell `y` keeps the table at `y`. -/
private theorem deriveIdeal_run_table_keep (y : Y) {α : Type} (oa : OracleComp (DeriveSpec Y) α)
    (h : IsQueryBoundP oa (fun t => t = .inr y) 0) (s : DeriveState Y) :
    ∀ z ∈ support ((simulateQ (deriveIdealImpl Dset) oa).run s), z.2.table y = s.table y := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a =>
    intro z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    rfl
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    have ht : t ≠ .inr y := h.1.resolve_right (lt_irrefl 0)
    have hk : ∀ u, IsQueryBoundP (k u) (fun t => t = .inr y) 0 := fun u => by simpa [ht] using h.2 u
    intro z hz
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map, StateT.run_bind, support_bind, Set.mem_iUnion, exists_prop] at hz
    obtain ⟨z₁, hz₁, hz⟩ := hz
    rw [ih z₁.1 (hk z₁.1) z₁.2 z hz]
    rcases t with (n | b) | x
    · simp only [deriveIdealImpl, StateT.run_mk, support_map, Set.mem_image] at hz₁
      obtain ⟨_, -, rfl⟩ := hz₁
      rfl
    · simp only [deriveIdealImpl, StateT.run_mk, support_map, Set.mem_image] at hz₁
      obtain ⟨_, -, rfl⟩ := hz₁
      rfl
    · simp only [deriveIdealImpl, StateT.run_mk, support_map, Set.mem_image] at hz₁
      obtain ⟨r, hr, rfl⟩ := hz₁
      exact randomOracle_run_other x s.table hr y fun e => ht (e ▸ rfl)

private theorem isQueryBoundP_liftM_cell (y : Y) {α : Type} (x : ProbComp α) :
    IsQueryBoundP (liftM x : OracleComp (DeriveSpec Y) α) (fun t => t = .inr y) 0 := by
  induction x using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    simp only [liftM_bind]
    exact isQueryBoundP_bind_zero _ _ ((isQueryBoundP_query_iff (spec := DeriveSpec Y) _
      (.inl (.inl t)) _).2 fun h => by cases h) fun r => ih r

end Table

variable {C : Committee}

/-- A point of the top layer. -/
def IsTopPoint : Tsig.Point → Prop
  | .chain layer _ _ _ => layer = .top
  | .randomizer layer _ => layer = .top

/-- **A pad cell** is a mask cell at a top point with the reserved pad message. -/
def IsPadKeyCell : KeyCell C → Prop
  | .inl _ => False
  | .inr (x, message, _) => IsTopPoint x ∧ message = ⟨0, 0, 1, 0⟩

variable (D : Coalition C)

/-- A hidden call at a pad cell. -/
def IsPadCall : (DeriveOverSpec (TopX C D)).Domain → Prop
  | .inr (.inr x) => IsPadKeyCell x.2
  | _ => False

/-- **A computation that never reads the pad cells.** -/
def NoPadRead {α : Type} (oa : OracleComp (DeriveOverSpec (TopX C D)) α) : Prop :=
  IsQueryBoundP oa (IsPadCall D) 0

/-- **The states with no value at the pad cells.** -/
private def PadFresh (s : DeriveState {x // TopMatched D x}) : Prop :=
  ∀ y : {x // TopMatched D x}, IsPadKeyCell y.1.2 → s.table y = none

variable {D}

/-- A computation that never reads the pad cells never calls a matched pad cell. -/
private theorem noPadRead_inner (enc : TopX C D → HashInput) {α : Type} (oa : OracleComp (DeriveOverSpec (TopX C D)) α)
    (h : NoPadRead D oa) (y : {x // TopMatched D x}) (hy : IsPadKeyCell y.1.2) :
    IsQueryBoundP (simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl oa))
      (fun t => t = .inr y) 0 := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    unfold NoPadRead at h
    rw [isQueryBoundP_query_bind_iff] at h
    have ht : ¬ IsPadCall D t := h.1.resolve_right (lt_irrefl 0)
    have hk : ∀ u, IsQueryBoundP (k u) (IsPadCall D) 0 := fun u => by simpa [ht] using h.2 u
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query, id_map]
    refine isQueryBoundP_bind_zero _ _ ?_ fun u => ih u (hk u)
    rcases t with n | b | x
    · simp only [deriveOverImpl, HasQuery.instOfMonadLift_query]
      exact (isQueryBoundP_query_iff _ _ _).2 fun e => by cases e
    · simp only [deriveOverImpl, HasQuery.instOfMonadLift_query]
      exact (isQueryBoundP_query_iff _ _ _).2 fun e => by cases e
    · simp only [deriveOverImpl, simulateQ_HasQuery_query, deriveRestrictImpl]
      split
      · next hm =>
        refine (isQueryBoundP_query_iff _ _ _).2 fun e => (ht ?_).elim
        have e' : (⟨x, hm⟩ : {x // TopMatched D x}) = y := Sum.inr.inj e
        subst e'
        exact hy
      · exact (isQueryBoundP_query_iff _ _ _).2 fun e => by cases e

/-- The uniform pads of the indices of `l` drawn one by one into `acc`. -/
private def drawPadsFrom : List (CellPadIndex C) → (CellPadIndex C → Digest) → ProbComp (CellPadIndex C → Digest)
  | [], acc => pure acc
  | idx :: l, acc => do
      let r ← $ᵗ BitVec 128
      drawPadsFrom l (Function.update acc idx (Tsig.lanes2 r))

variable {u : {n : KeyName C // Hidden D n} → Seed} {w : SeedPriv C} {enc : TopX C D → HashInput}

/-- Reading the low half of a fresh matched cell gives a uniform digest before a continuation
that avoids the cell. -/
private theorem lawAt_cellCall_fresh (oa : OracleComp (DeriveOverSpec (TopX C D)) Digest) (y : {x // TopMatched D x})
    (hoa : simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl oa) = cellCall _ (.inr y))
    (s : DeriveState {x // TopMatched D x}) (hy : s.table y = none) {β : Type}
    (K : Digest → OracleComp (DeriveOverSpec (TopX C D)) β)
    (hK : ∀ d, IsQueryBoundP (simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl (K d)))
      (fun t => t = .inr y) 0) :
    LawAt (topDset D w) enc (TopMatched D) (oa >>= K)
      ((liftM ($ᵗ BitVec 128 : ProbComp _) : OracleComp (DeriveOverSpec (TopX C D)) _) >>= fun b =>
        K (Tsig.lanes2 b)) s := by
  unfold LawAt
  have e₁ : (world (topDset D w) enc (TopMatched D) (oa >>= K)).run s =
      (simulateQ (deriveIdealImpl (topDset D w))
        ((liftM ((DeriveSpec {x // TopMatched D x}).query (.inr y)) :
          OracleComp (DeriveSpec {x // TopMatched D x}) HashOutput) >>= fun r =>
          simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl (K (lowHalf r))))).run s := by
    simp only [world, simulateQ_bind, hoa, cellCall, bind_map_left]
  have e₂ : (world (topDset D w) enc (TopMatched D)
      ((liftM ($ᵗ BitVec 128 : ProbComp _) : OracleComp (DeriveOverSpec (TopX C D)) _) >>= fun b =>
        K (Tsig.lanes2 b))).run s =
      ($ᵗ BitVec 128 : ProbComp _) >>= fun b => (world (topDset D w) enc (TopMatched D) (K (Tsig.lanes2 b))).run s := by
    simp only [world, simulateQ_bind, restrictOver_liftM, StateT.run_bind, deriveIdeal_run_liftM, bind_map_left]
  conv_lhs => rw [e₁]
  conv_rhs => rw [e₂]
  have h := deriveIdeal_table_pad (Dset := topDset D w) y s hy (Equiv.refl _)
    (fun r => simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl (K (lowHalf r))))
    (fun r => hK _)
  have h' := h.map fun t => (t.1, t.2.2)
  simp only [Functor.map_map, map_bind, Equiv.refl_apply] at h'
  refine h'.trans ?_
  rw [map_bind]
  have hl := lanes2_uniform_eq_lowHalf (β := β × List HashInput) fun d =>
    (fun a => (a.1, a.2.log)) <$> (simulateQ (deriveIdealImpl (topDset D w))
      (simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl (K d)))).run s
  exact hl.symm

/-- The reads of the pads of `l` never call a cell that is no pad cell of a valid index of `l`. -/
private theorem readPadsFrom_noCall {dealer : Tsig.Dealer C} (y : {x // TopMatched D x}) :
    ∀ (l : List (CellPadIndex C)) (acc : CellPadIndex C → Digest),
      (∀ b J c i last, (b, J, c, i) ∈ l → (honestSigners D J).getLast? = some last →
        i ∈ (honestSigners D J).dropLast →
          maskCell D u enc ((dealer.keys i).pairKey last) (padPoint b c) ⟨0, 0, 1, 0⟩ J ≠ .inr y) →
      IsQueryBoundP (simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl
        (readPadsFrom (namedOver D u) D dealer l acc))) (fun t => t = .inr y) 0
  | [], acc, _ => by simp [readPadsFrom]
  | (b, J, c, i) :: l, acc, h => by
    simp only [readPadsFrom, simulateQ_bind]
    refine isQueryBoundP_bind_zero _ _ ?_ fun r =>
      readPadsFrom_noCall y l _ fun b J c i last hm => h b J c i last (List.mem_cons_of_mem _ hm)
    rcases hlast : (honestSigners D J).getLast? with _ | last
    · simp only [padRead, hlast, simulateQ_map, restrictOver_liftM]
      exact (isQueryBoundP_map_iff _ _ _).2 (isQueryBoundP_liftM_cell y _)
    · by_cases hi : i ∈ (honestSigners D J).dropLast
      · simp only [padRead, hlast, hi, ite_true]
        rw [namedOver_mask_restrict]
        exact cellCall_noCall _ y (h b J c i last List.mem_cons_self hlast hi)
      · simp only [padRead, hlast, hi, ite_false, simulateQ_map, restrictOver_liftM]
        exact (isQueryBoundP_map_iff _ _ _).2 (isQueryBoundP_liftM_cell y _)

/-- **The reads of the pads are uniform draws** from a state with no value at the pad cells, before
a run that never reads the pad cells. -/
private theorem readPadsFrom_lawAt (hu : TopPlaceholders D w u) {dealer : Tsig.Dealer C}
    (hd : dealer.pairKeys = (mergePriv D w (placePriv D u)).pair) {β : Type}
    (R : (CellPadIndex C → Digest) → OracleComp (DeriveOverSpec (TopX C D)) β) (hR : ∀ pads, NoPadRead D (R pads)) :
    ∀ (l : List (CellPadIndex C)) (acc : CellPadIndex C → Digest) (s : DeriveState {x // TopMatched D x}),
      l.Nodup → PadFresh D s →
      LawAt (topDset D w) enc (TopMatched D) (readPadsFrom (namedOver D u) D dealer l acc >>= R)
        ((liftM (drawPadsFrom l acc) : OracleComp (DeriveOverSpec (TopX C D)) _) >>= R) s
  | [], acc, s, _, _ => by
    simp only [readPadsFrom, drawPadsFrom, pure_bind, liftM_pure]
    exact LawAt.of_eq rfl
  | (b, J, c, i) :: l, acc, s, hnd, hs => by
    have hnot : (b, J, c, i) ∉ l := (List.nodup_cons.1 hnd).1
    have eR : (liftM (drawPadsFrom ((b, J, c, i) :: l) acc) : OracleComp (DeriveOverSpec (TopX C D)) _) >>= R =
        (liftM ($ᵗ BitVec 128 : ProbComp _) : OracleComp (DeriveOverSpec (TopX C D)) _) >>= fun r =>
          (liftM (drawPadsFrom l (Function.update acc (b, J, c, i) (Tsig.lanes2 r))) :
            OracleComp (DeriveOverSpec (TopX C D)) _) >>= R := by
      simp only [drawPadsFrom, liftM_bind, bind_assoc]
    rw [eR]
    have hmid : LawAt (topDset D w) enc (TopMatched D)
        ((liftM ($ᵗ BitVec 128 : ProbComp _) : OracleComp (DeriveOverSpec (TopX C D)) _) >>= fun r =>
          readPadsFrom (namedOver D u) D dealer l (Function.update acc (b, J, c, i) (Tsig.lanes2 r)) >>= R)
        ((liftM ($ᵗ BitVec 128 : ProbComp _) : OracleComp (DeriveOverSpec (TopX C D)) _) >>= fun r =>
          (liftM (drawPadsFrom l (Function.update acc (b, J, c, i) (Tsig.lanes2 r))) :
            OracleComp (DeriveOverSpec (TopX C D)) _) >>= R) s := by
      refine lawAt_bind_right _ s fun z hz => ?_
      have hz₂ : z.2 = s := by
        simp only [world, restrictOver_liftM, deriveIdeal_run_liftM, support_map, Set.mem_image] at hz
        obtain ⟨_, -, rfl⟩ := hz
        rfl
      rw [hz₂]
      exact readPadsFrom_lawAt hu hd R hR l _ s (List.nodup_cons.1 hnd).2 hs
    refine LawAt.trans ?_ hmid
    simp only [readPadsFrom, bind_assoc]
    rcases hlast : (honestSigners D J).getLast? with _ | last
    · simp only [padRead, hlast, bind_map_left]
      exact LawAt.of_eq rfl
    · by_cases hi : i ∈ (honestSigners D J).dropLast
      · simp only [padRead, hlast, hi, ite_true]
        obtain ⟨y, hy, hy₂⟩ := padMaskCell (enc := enc) hu hd hlast hi (padPoint b c) ⟨0, 0, 1, 0⟩
        have hpad : IsPadKeyCell y.1.2 := by
          rw [hy₂]
          rcases c with _ | ⟨l, mu⟩ <;> exact ⟨rfl, rfl⟩
        refine lawAt_cellCall_fresh _ y (by rw [namedOver_mask_restrict, hy]) s (hs y hpad) _ fun d => ?_
        simp only [simulateQ_bind]
        refine isQueryBoundP_bind_zero _ _ (readPadsFrom_noCall y l _ fun b' J' c' i' last' hm hlast' hi' e => ?_)
          fun pads => noPadRead_inner enc _ (hR pads) y hpad
        rw [← hy] at e
        exact hnot (padCell_injective hu hd hlast' hi' hlast hi e ▸ hm)
      · simp only [padRead, hlast, hi, ite_false, bind_map_left]
        exact LawAt.of_eq rfl

/-- **The pads drawn one by one are uniform** at the indices of `l`. -/
private theorem drawPadsFrom_evalDistEq :
    ∀ (l : List (CellPadIndex C)), l.Nodup → ∀ acc : CellPadIndex C → Digest,
      drawPadsFrom l acc =ᵈ (fun (f : CellPadIndex C → BitVec 128) idx =>
        if idx ∈ l then Tsig.lanes2 (f idx) else acc idx) <$> ($ᵗ (CellPadIndex C → BitVec 128) : ProbComp _)
  | [], _, acc => by
    simp only [drawPadsFrom, List.not_mem_nil, ite_false, map_eq_bind_pure_comp, Function.comp_def]
    exact (EvalDistEq.bind_const _ _).symm
  | idx :: l, hnd, acc => by
    have hnot : idx ∉ l := (List.nodup_cons.1 hnd).1
    simp only [drawPadsFrom]
    refine (EvalDistEq.bind_right _ fun r => drawPadsFrom_evalDistEq l (List.nodup_cons.1 hnd).2 _).trans ?_
    let H : (CellPadIndex C → BitVec 128) → CellPadIndex C → Digest :=
      fun g idx' => if idx' ∈ idx :: l then Tsig.lanes2 (g idx') else acc idx'
    have e : ∀ (r : BitVec 128) (f : CellPadIndex C → BitVec 128),
        (fun idx' => if idx' ∈ l then Tsig.lanes2 (f idx') else Function.update acc idx (Tsig.lanes2 r) idx') =
          H (Function.update f idx r) := by
      intro r f
      funext idx'
      by_cases h₁ : idx' = idx
      · subst h₁
        simp [H, hnot]
      · by_cases h₂ : idx' ∈ l <;> simp [H, h₁, h₂]
    have hbij : Function.Bijective (Function.uncurry fun (r : BitVec 128) (g : CellPadIndex C → BitVec 128) =>
        (Function.update g idx r, g idx)) := by
      refine Function.bijective_iff_has_inverse.2 ⟨fun p => (p.1 idx, Function.update p.1 idx p.2), ?_, ?_⟩
      · rintro ⟨r, g⟩
        simp
      · rintro ⟨h, v⟩
        simp
    have hpair := SampleableType.evalDistEq_uniformSample_pair_of_bijective hbij
    have hprod := SampleableType.evalDistEq_uniformSample_pair_of_bijective
      (f := (Prod.mk : (CellPadIndex C → BitVec 128) → BitVec 128 → _)) Function.bijective_id
    have hupd : (do
        let r ← ($ᵗ BitVec 128 : ProbComp _)
        let g ← ($ᵗ (CellPadIndex C → BitVec 128) : ProbComp _)
        pure (Function.update g idx r)) =ᵈ ($ᵗ (CellPadIndex C → BitVec 128) : ProbComp _) := by
      have h₁ := (hpair.trans hprod.symm).map Prod.fst
      simp only [map_bind, map_pure] at h₁
      refine h₁.trans ?_
      refine (EvalDistEq.bind_right _ fun a => EvalDistEq.bind_const _ _).trans ?_
      simp only [bind_pure]
      exact EvalDistEq.rfl
    have hupd' := hupd.map H
    simp only [map_bind, map_pure] at hupd'
    simp only [map_eq_bind_pure_comp, Function.comp_def, e]
    simp only [map_eq_bind_pure_comp, Function.comp_def] at hupd'
    exact hupd'

/-- The pads drawn at all indices are the pads of `samplePads`, before each run. -/
private theorem lawAt_drawPads_samplePads {β : Type} (R : (CellPadIndex C → Digest) → OracleComp (DeriveOverSpec (TopX C D)) β)
    (s : DeriveState {x // TopMatched D x}) :
    LawAt (topDset D w) enc (TopMatched D)
      ((liftM (drawPadsFrom (Finset.univ : Finset (CellPadIndex C)).toList fun _ => ⟨0, 0⟩) :
        OracleComp (DeriveOverSpec (TopX C D)) _) >>= R)
      ((samplePads : OracleComp (DeriveOverSpec (TopX C D)) (CellPadIndex C → Digest)) >>= R) s := by
  unfold LawAt
  simp only [world, samplePads, simulateQ_bind, restrictOver_liftM, StateT.run_bind,
    deriveIdeal_run_liftM, bind_map_left, map_bind]
  refine (EvalDistEq.bind_left (drawPadsFrom_evalDistEq _ (Finset.nodup_toList _) _) _).trans ?_
  simp only [Finset.mem_toList, Finset.mem_univ, ite_true, bind_map_left]
  exact EvalDistEq.rfl

section Bodies

variable {ι : Type} {hs : OracleSpec ι} (hash : Tsig.Hash C (OracleComp (unifSpec + hs)))
  (D) (forgerHash : QueryImpl (unifSpec + HashSpec) (OracleComp (unifSpec + hs)))

/-- `simCallBody` with the fixed pads `pads`. -/
def fixedPadsBody (B : TopForger HashSpec C) (publicParam : BitVec 128) (seeds : C.Term → Seed)
    (pairKeys : C.Pair → Seed) (pads : CellPadIndex C → Digest) :=
  flagCallBodyOver hash D forgerHash
    (fun dealer => do
      let top ← dealerTree hash dealer.publicParam dealer.seeds .top
      pure (top, pads))
    (fun pads => topFlagAnswerOver hash D (simPart hash D pads) (realTopSearch hash)) B publicParam seeds pairKeys

end Bodies

variable (D) in
/-- With fixed pads and an encodable committee, the simulated parts make no hidden pad-cell
query. They use masks for root messages or at bottom points. -/
def PadFrame : Prop :=
  C.n ≤ 32 → ∀ (B : TopForger HashSpec C) (publicParam : BitVec 128) (w : SeedPriv C)
    (u : {n : KeyName C // Hidden D n} → Seed), TopPlaceholders D w u → ∀ pads : CellPadIndex C → Digest,
    NoPadRead D (fixedPadsBody D (namedOver D u) forgerOver B publicParam (mergePriv D w (placePriv D u)).term
      (mergePriv D w (placePriv D u)).pair pads)

/-- `PadsReadLaw` from `PadFrame`. -/
private theorem padsReadLaw_of_padFrame {Th : HashInput → HashOutput} (h : PadFrame D) : PadsReadLaw D Th := by
  intro hn B publicParam w v u hu hg
  have key : LawAt (topDset D w) (topEnc D v) (TopMatched D)
      (readSimBody (namedOver D u) D forgerOver B publicParam (mergePriv D w (placePriv D u)).term
        (mergePriv D w (placePriv D u)).pair)
      (simCallBody (namedOver D u) D forgerOver B publicParam (mergePriv D w (placePriv D u)).term
        (mergePriv D w (placePriv D u)).pair) ⟨baseCache Th, ∅, []⟩ := by
    have hfr := h hn B publicParam w u hu
    unfold fixedPadsBody flagCallBodyOver flagCallRunOver at hfr
    unfold readSimBody simCallBody readPads flagCallBodyOver flagCallRunOver
    simp only [bind_assoc, pure_bind] at hfr ⊢
    have hA := isQueryBoundP_zero_of_bind _ _ (hfr fun _ => ⟨0, 0⟩)
    refine lawAt_bind_right _ _ fun z hz => ?_
    have hz₁ := mem_support_of_world _ _ hz
    have hB := isQueryBoundP_zero_of_bind _ _ (hA.2 z.1 hz₁)
    refine lawAt_bind_right _ _ fun z' hz' => ?_
    have hz'₁ := mem_support_of_world _ _ hz'
    have hfresh : PadFresh D z'.2 := by
      intro y hy
      rw [deriveIdeal_run_table_keep y _ (noPadRead_inner _ _ hB.1 y hy) z.2 z' hz',
        deriveIdeal_run_table_keep y _ (noPadRead_inner _ _ hA.1 y hy) _ z hz]
      rfl
    refine (readPadsFrom_lawAt hu rfl _ (fun pads => ?_) _ _ z'.2 (Finset.nodup_toList _) hfresh).trans
      (lawAt_drawPads_samplePads _ z'.2)
    exact (isQueryBoundP_zero_of_bind _ _
      ((isQueryBoundP_zero_of_bind _ _ (hfr pads)).2 z.1 hz₁)).2 z'.1 hz'₁
  have e := key.map fun q => (q.1.2.1, q.2)
  simp only [Functor.map_map] at e
  exact e

/-- **The top session claim from `PadFrame`, `MaskPadsLaw` and the joint identity**, within the
quorum encoding limit. -/
theorem topSessionEmulation_of_padFrame (Th : HashInput → HashOutput) (hn : C.n ≤ 32)
    (hframe : ∀ D : Coalition C, PadFrame D) (hmask : ∀ D : Coalition C, MaskPadsLaw D Th)
    (joint : TopJointIdentity (C := C) Th) : topSessionEmulation (C := C) Th :=
  topSessionEmulation_of_padsReadLaw Th hn (fun D => padsReadLaw_of_padFrame (hframe D)) hmask joint

end ThresholdLeanXmss.Dkg.TreeGeneration.TopParts
