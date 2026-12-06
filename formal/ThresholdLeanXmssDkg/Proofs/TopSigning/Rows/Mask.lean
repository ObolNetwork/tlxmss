module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Rows.Unused
public import ThresholdLeanXmssDkg.Proofs.TopSigning.Rows.Commit

/-!
# The parts and the flags on the matched cells

A mask call of `namedOver` on the matched cells is one term call (`maskCell`), so `Eval'` is the sum
of term calls (`namedOver_eval_restrict`).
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
open OracleComp OracleSpec
open ThresholdLeanXmss.Tprf (lowHalf)

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} (D : Coalition C) (u : {n : KeyName C // Hidden D n} → Seed)
  (enc : TopX C D → HashInput)

/-- **A mask cell** selects the matched cell for a placeholder pair key or the byte input for
another key. -/
def maskCell (key : Seed) (x : Tsig.Point) (message : Message) (J : C.Quorum) :
    HashInput ⊕ {x : TopX C D // TopMatched D x} :=
  match topPlaceName D u key with
  | some n => if h : TopMatched D (n, .inr (x, message, J)) then .inr ⟨(n, .inr (x, message, J)), h⟩
      else .inl (enc (n, .inr (x, message, J)))
  | none => .inl (listEquivByteArray.symm (Tsig.maskInput key x message J))

/-- A named mask call restricted to matched cells reads the corresponding mask cell. -/
theorem namedOver_mask_restrict (key : Seed) (x : Tsig.Point) (message : Message) (J : C.Quorum) :
    simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl
      ((namedOver D u).mask key x message J)) = cellCall _ (maskCell D u enc key x message J) := by
  change simulateQ _ (simulateQ deriveOverImpl (simulateQ deriveBackImpl ((namedTsig D u).mask key x message J))) = _
  cases h : topPlaceName D u key with
  | none =>
    have e : (namedTsig D u).mask key x message J =
        simulateQ (liftDerive (X := TopX C D)) ((Tsig.romHash C).mask key x message J) := by
      simp only [namedTsig, h]
      rfl
    rw [e]
    simp only [Tsig.romHash, Tsig.Hash.ofBytes, maskCell, h, cellCall]
    rfl
  | some n =>
    have e : (namedTsig D u).mask key x message J =
        lowHalf <$> (liftM ((DeriveSpec (TopX C D)).query (.inr (n, .inr (x, message, J)))) :
          OracleComp _ HashOutput) := by
      simp only [namedTsig, h, hiddenBytes]
      rfl
    rw [e]
    simp only [maskCell, simulateQ_map, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      simulateQ_HasQuery_query, deriveBackImpl, deriveOverImpl]
    by_cases hm : TopMatched D (n, .inr (x, message, J))
    · simp only [deriveRestrictImpl, hm, dite_true, cellCall, HasQuery.instOfMonadLift_query, h]
    · simp only [deriveRestrictImpl, hm, dite_false, cellCall, HasQuery.instOfMonadLift_query, h]

/-- **`Eval'` on the matched cells** is the sum of the term calls of its PRF calls and of its mask
calls. -/
private theorem namedOver_eval_restrict (keys : Tsig.Keys C) (i : C.Party) (J : C.Quorum) (x : Tsig.Point)
    (message : Message) :
    simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl
      (Tsig.eval (namedOver D u) keys i J x message)) =
      ((C.terms.filter (· ∈ Tsig.L J i)).map fun T => prfCell D u enc (keys.seed T) x).mapM (cellCall _) >>=
        fun terms => ((C.parties.filter fun j => j ∈ J.1 ∧ j ≠ i).map fun j =>
          maskCell D u enc (keys.pairKey j) x message J).mapM (cellCall _) >>= fun masks =>
        pure ((terms ++ masks).foldl Tsig.xor ⟨0, 0⟩) := by
  simp only [Tsig.eval, simulateQ_bind, simulateQ_pure, simulateQ_listMapM, namedOver_prf_restrict,
    namedOver_mask_restrict, listMapM_map]

variable {D u enc}

/-- A matched PRF cell contains the point of the PRF call. -/
theorem prfCell_eq_inr {seed : Seed} {x : Tsig.Point} {y : {x : TopX C D // TopMatched D x}}
    (h : prfCell D u enc seed x = .inr y) : y.1.2 = .inl x := by
  unfold prfCell at h
  split at h
  · split_ifs at h
    simp only [Sum.inr.injEq] at h
    rw [← h]
  · simp at h

/-- A matched mask cell identifies the key placeholder, point, message and quorum of the call.
-/
theorem maskCell_eq_inr {key : Seed} {x : Tsig.Point} {message : Message} {J : C.Quorum}
    {y : {x : TopX C D // TopMatched D x}} (h : maskCell D u enc key x message J = .inr y) :
    ∃ n, topPlaceName D u key = some n ∧ y.1 = (n, .inr (x, message, J)) := by
  unfold maskCell at h
  split at h
  · rename_i n hn
    split_ifs at h
    simp only [Sum.inr.injEq] at h
    exact ⟨n, hn, by rw [← h]⟩
  · simp at h

/-- The mask cell of a hidden pair on the merged keys of placeholders is its matched cell. -/
theorem maskCell_hidden {w : SeedPriv C} (hu : TopPlaceholders D w u) (p : C.Pair) (hp : Hidden D (.pair p))
    (x : Tsig.Point) (message : Message) (J : C.Quorum) :
    maskCell D u enc ((mergePriv D w (placePriv D u)).pair p) x message J =
      .inr ⟨(⟨.pair p, hp⟩, .inr (x, message, J)), trivial⟩ := by
  have e : (mergePriv D w (placePriv D u)).pair p = u ⟨.pair p, hp⟩ := by
    simp only [mergePriv, placePriv, hp, ↓reduceIte, ↓reduceDIte]
  rw [e]
  simp only [maskCell, topPlaceName_place hu.1]
  have hm : TopMatched D (⟨.pair p, hp⟩, .inr (x, message, J)) := trivial
  simp only [hm, dite_true]

/-- The mask cell of an open pair on the merged keys is the byte call at its key cell. -/
theorem maskCell_open {w : SeedPriv C} (hu : TopPlaceholders D w u) (p : C.Pair) (hp : ¬ Hidden D (.pair p))
    (x : Tsig.Point) (message : Message) (J : C.Quorum) :
    maskCell D u enc ((mergePriv D w (placePriv D u)).pair p) x message J =
      .inl (keyCell (C := C) (w.pair p) (.inr (x, message, J))) ∧ w.pair p ∈ openValues D w := by
  have e : (mergePriv D w (placePriv D u)).pair p = w.pair p := by
    simp only [mergePriv, hp, ↓reduceIte]
  have ho : w.pair p ∈ openValues D w := ⟨.pair p, by simp, hp, rfl⟩
  have hnone : topPlaceName D u (w.pair p) = none :=
    topPlaceName_none fun ⟨n, hn⟩ => hu.2.1 n (by rw [hn]; exact ho)
  refine ⟨?_, ho⟩
  rw [e]
  simp only [maskCell, hnone]
  rfl

/-- **An unused `F` on the merged keys is no call** in the ideal world on the matched cells, for
the law of the output and of the log, before each run. -/
theorem deriveIdeal_F_drop (hn : C.n ≤ 32) {w : SeedPriv C} (hu : TopPlaceholders D w u) (x : Tsig.Point)
    {α : Type} (oa : OracleComp (DeriveSpec {x : TopX C D // TopMatched D x}) α)
    (s : DeriveState {x : TopX C D // TopMatched D x}) :
    (fun w => (w.1, w.2.log)) <$> (simulateQ (deriveIdealImpl (topDset D w))
        (simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl
          (Tsig.F (namedOver D u) (mergePriv D w (placePriv D u)).term x)) >>= fun _ => oa)).run s =ᵈ
      (fun w => (w.1, w.2.log)) <$> (simulateQ (deriveIdealImpl (topDset D w)) oa).run s := by
  rw [namedOver_F_restrict, bind_assoc]
  simp only [pure_bind, simulateQ_bind, StateT.run_bind]
  refine deriveIdeal_cellCalls_drop_any _ (fun b hb => ?_) oa s
  obtain ⟨T, -, hTb⟩ := List.mem_map.1 hb
  by_cases hT : Hidden D (.term T)
  · simp [prfCell_hidden hu T hT x] at hTb
  · simp only [(prfCell_open hu T hT x).1, Sum.inl.injEq] at hTb
    rw [← hTb]
    exact keyCell_not_mem_topDset D w hn (prfCell_open (enc := enc) hu T hT x).2 _

/-- **Unused signing parts** can be omitted before a continuation in the ideal world without
changing the law of its output and log. -/
private theorem deriveIdeal_eval_drop (hn : C.n ≤ 32) {w : SeedPriv C} (hu : TopPlaceholders D w u)
    (dealer : Tsig.Dealer C) (hseeds : dealer.seeds = (mergePriv D w (placePriv D u)).term)
    (hpairs : dealer.pairKeys = (mergePriv D w (placePriv D u)).pair) (i : C.Party) (J : C.Quorum)
    (x : Tsig.Point) (message : Message) {α : Type} (oa : OracleComp (DeriveSpec {x : TopX C D // TopMatched D x}) α)
    (s : DeriveState {x : TopX C D // TopMatched D x}) :
    (fun w => (w.1, w.2.log)) <$> (simulateQ (deriveIdealImpl (topDset D w))
        (simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl
          (Tsig.eval (namedOver D u) (dealer.keys i) i J x message)) >>= fun _ => oa)).run s =ᵈ
      (fun w => (w.1, w.2.log)) <$> (simulateQ (deriveIdealImpl (topDset D w)) oa).run s := by
  rw [namedOver_eval_restrict]
  have h := deriveIdeal_cellCalls_drop_any (Dset := topDset D w)
    (((C.terms.filter (· ∈ Tsig.L J i)).map fun T => prfCell D u enc ((dealer.keys i).seed T) x) ++
      (C.parties.filter fun j => j ∈ J.1 ∧ j ≠ i).map fun j =>
        maskCell D u enc ((dealer.keys i).pairKey j) x message J) (fun b hb => ?_) oa s
  · rw [List.mapM_append] at h
    simpa only [bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure] using h
  rcases List.mem_append.1 hb with hb | hb
  · obtain ⟨T, hT, hTb⟩ := List.mem_map.1 hb
    have hL : T ∈ Tsig.L J i := (List.mem_filter.1 hT).2 |> of_decide_eq_true
    simp only [Tsig.L, Finset.mem_filter, Finset.mem_univ, true_and] at hL
    have hh : i ∈ C.holders T := Finset.mem_compl.2 (Finset.mem_sdiff.mp (Finset.mem_of_min hL)).2
    have e : (dealer.keys i).seed T = dealer.seeds T := by simp [Tsig.Dealer.keys, hh]
    rw [e, hseeds] at hTb
    by_cases hTh : Hidden D (.term T)
    · simp [prfCell_hidden hu T hTh x] at hTb
    · simp only [(prfCell_open hu T hTh x).1, Sum.inl.injEq] at hTb
      rw [← hTb]
      exact keyCell_not_mem_topDset D w hn (prfCell_open (enc := enc) hu T hTh x).2 _
  · obtain ⟨j, hj, hjb⟩ := List.mem_map.1 hb
    have hji : j ≠ i := by
      have := (List.mem_filter.1 hj).2
      simp only [decide_eq_true_eq] at this
      exact this.2
    have e : (dealer.keys i).pairKey j = dealer.pairKeys (C.pairOf i j (Ne.symm hji)) := by
      simp [Tsig.Dealer.keys, hji]
    rw [e, hpairs] at hjb
    by_cases hp : Hidden D (.pair (C.pairOf i j (Ne.symm hji)))
    · simp [maskCell_hidden hu _ hp] at hjb
    · simp only [(maskCell_open hu _ hp x message J).1, Sum.inl.injEq] at hjb
      rw [← hjb]
      exact keyCell_not_mem_topDset D w hn (maskCell_open (enc := enc) hu _ hp x message J).2 _

section Generic

variable {X : Type} [DecidableEq X] {Dset : Set HashInput}

/-- **An unused computation with only byte calls outside `Dset` is no call**, for the law of the
output and of the log, before each run. -/
private theorem deriveIdeal_freeCalls_drop {α β : Type} (oa : OracleComp (DeriveSpec X) α)
    (h : IsQueryBoundP oa (fun t => ¬ IsFreeCall Dset t) 0) (ob : OracleComp (DeriveSpec X) β)
    (s : DeriveState X) :
    (fun w => (w.1, w.2.log)) <$> (simulateQ (deriveIdealImpl Dset) (oa >>= fun _ => ob)).run s =ᵈ
      (fun w => (w.1, w.2.log)) <$> (simulateQ (deriveIdealImpl Dset) ob).run s := by
  let _ : MeasurableSpace (β × List HashInput) := ⊤
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => simp only [pure_bind]; exact EvalDistEq.rfl
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    have ht : IsFreeCall Dset t := not_not.1 (h.1.resolve_right (lt_irrefl 0))
    have hk : ∀ u, IsQueryBoundP (k u) (fun t => ¬ IsFreeCall Dset t) 0 := fun u => by
      simpa [ht] using h.2 u
    rcases t with (n | b) | x
    · exact ht.elim
    · refine EvalDistEq.of_evalDist_eq ?_
      simp only [bind_assoc, simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
        id_map, StateT.run_bind, map_bind]
      rw [evalDist_bind_congr_of_support _ _ (fun z => (fun w => (w.1, w.2.log)) <$>
        (simulateQ (deriveIdealImpl Dset) ob).run z.2) fun z _ => by
          have := (ih z.1 (hk z.1) z.2).evalDist_eq
          simp only [simulateQ_bind, StateT.run_bind] at this
          rw [← map_bind]
          exact this]
      rw [← map_bind]
      exact (deriveIdeal_byte_drop b ht ob s).evalDist_eq
    · exact ht.elim

end Generic

/-- **An unused commitment is no call** in the ideal world on the matched cells, for the law of the
output and of the log, before each run. -/
private theorem deriveIdeal_commitmentAt_drop (w : SeedPriv C) (publicParam : PublicParam) (layer : Layer) (e : UInt32)
    (ρ : Digest) {α : Type} (oa : OracleComp (DeriveSpec {x : TopX C D // TopMatched D x}) α)
    (s : DeriveState {x : TopX C D // TopMatched D x}) :
    (fun w => (w.1, w.2.log)) <$> (simulateQ (deriveIdealImpl (topDset D w))
        (simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl
          (commitmentAt (namedOver D u) publicParam layer e ρ)) >>= fun _ => oa)).run s =ᵈ
      (fun w => (w.1, w.2.log)) <$> (simulateQ (deriveIdealImpl (topDset D w)) oa).run s :=
  deriveIdeal_freeCalls_drop _ (freeCalls_restrict D w enc _
    (isQueryBoundP_bind_zero _ _ (namedOver_lanes_freeByte D u w _
      (lanesBytes_commitment_byte publicParam layer e ρ)) fun _ => isQueryBoundP_pure _ _ _)) oa s

/-- **An unused binding event of round 2 is no call** in the ideal world on the matched cells, for
the law of the output and of the log, before each run. It reads the own part and one commitment. -/
private theorem deriveIdeal_bindingEvent_drop (hn : C.n ≤ 32) {w : SeedPriv C} (hu : TopPlaceholders D w u)
    (st : Tsig.SignerState C) (hseeds : st.dealer.seeds = (mergePriv D w (placePriv D u)).term)
    (hpairs : st.dealer.pairKeys = (mergePriv D w (placePriv D u)).pair) (i : C.Party) (J : C.Quorum)
    (b : Fin (2 ^ LAYER_HEIGHT)) (tree : Tsig.BottomTree) (publicParam : PublicParam) (top : GenTree)
    (parts : C.Party → Digest) (ρ : Digest) {α : Type}
    (oa : OracleComp (DeriveSpec {x : TopX C D // TopMatched D x}) α)
    (s : DeriveState {x : TopX C D // TopMatched D x}) :
    (fun w => (w.1, w.2.log)) <$> (simulateQ (deriveIdealImpl (topDset D w))
        (simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl
          (bindingEventOver (namedOver D u) (realTopPart (namedOver D u) st i J b tree) publicParam J i top b
            parts ρ)) >>= fun _ => oa)).run s =ᵈ
      (fun w => (w.1, w.2.log)) <$> (simulateQ (deriveIdealImpl (topDset D w)) oa).run s := by
  have hRb : ∀ {β γ : Type} (ob : OracleComp (DeriveOverSpec (TopX C D)) β)
      (f : β → OracleComp (DeriveOverSpec (TopX C D)) γ),
      simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl (ob >>= f)) =
        simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl ob) >>= fun a =>
          simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl (f a)) := by
    intro β γ ob f
    simp only [simulateQ_bind]
  simp only [bindingEventOver, realTopPart, hRb, simulateQ_pure, bind_assoc, pure_bind]
  refine EvalDistEq.trans ?_ (deriveIdeal_eval_drop (enc := enc) hn hu st.dealer hseeds hpairs i J
    (.randomizer .top (topKey b)) (rootMessage tree.root) oa s)
  refine deriveIdeal_bind_congr (X := {x : TopX C D // TopMatched D x}) (Dset := topDset D w) _ _ (fun _ => oa) s
    fun z _ => ?_
  exact deriveIdeal_commitmentAt_drop w publicParam .top _ _ oa z.2

/-- If the continuation ignores the binding flag of the second round, omitting the flag
preserves the law of the output and log. -/
private theorem deriveIdeal_flagRound2_drop (hn : C.n ≤ 32) {w : SeedPriv C} (hu : TopPlaceholders D w u)
    (st : Tsig.SignerState C) (hseeds : st.dealer.seeds = (mergePriv D w (placePriv D u)).term)
    (hpairs : st.dealer.pairKeys = (mergePriv D w (placePriv D u)).pair) (top : GenTree) (i : C.Party)
    (J : C.Quorum) (b : Fin (2 ^ LAYER_HEIGHT)) (parts : C.Party → Digest) {α : Type}
    (k : TopSessionSpec C (.round2 i J b parts) × Tsig.SignerState C →
      OracleComp (DeriveSpec {x : TopX C D // TopMatched D x}) α)
    (s : DeriveState {x : TopX C D // TopMatched D x}) :
    (fun w => (w.1, w.2.log)) <$> (simulateQ (deriveIdealImpl (topDset D w))
        (simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl
          (topFlagAnswerOver (namedOver D u) D (realTopPart (namedOver D u)) (realTopSearch (namedOver D u))
            top st (.round2 i J b parts))) >>= fun r => k (r.1.1, r.2))).run s =ᵈ
      (fun w => (w.1, w.2.log)) <$> (simulateQ (deriveIdealImpl (topDset D w))
        (simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl
          (topAnswerWith (namedOver D u) D (realTopPart (namedOver D u)) (realTopSearch (namedOver D u))
            top st (.round2 i J b parts))) >>= k)).run s := by
  have hRb : ∀ {β γ : Type} (ob : OracleComp (DeriveOverSpec (TopX C D)) β)
      (f : β → OracleComp (DeriveOverSpec (TopX C D)) γ),
      simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl (ob >>= f)) =
        simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl ob) >>= fun a =>
          simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl (f a)) := by
    intro β γ ob f
    simp only [simulateQ_bind]
  have hmain : ∀ (st' : Tsig.SignerState C), st'.dealer = st.dealer → ∀ (tree : Tsig.BottomTree)
      (s' : DeriveState {x : TopX C D // TopMatched D x}),
      (fun w => (w.1, w.2.log)) <$> (simulateQ (deriveIdealImpl (topDset D w))
        (simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl
          (Tsig.F (namedOver D u) st'.dealer.seeds (.randomizer .top (topKey b)))) >>= fun ρ =>
        simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl
          (bindingEventOver (namedOver D u) (realTopPart (namedOver D u) st' i J b tree) st'.dealer.publicParam
            J i top b parts ρ)) >>= fun _ =>
        simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl
          (topSignRound2 (namedOver D u) (realTopPart (namedOver D u) st' i J b tree)
            (realTopSearch (namedOver D u) st' b tree) st'.dealer.publicParam J i top b parts)) >>= fun values =>
        k (values, st'))).run s' =ᵈ
      (fun w => (w.1, w.2.log)) <$> (simulateQ (deriveIdealImpl (topDset D w))
        (simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl
          (topSignRound2 (namedOver D u) (realTopPart (namedOver D u) st' i J b tree)
            (realTopSearch (namedOver D u) st' b tree) st'.dealer.publicParam J i top b parts)) >>= fun values =>
        k (values, st'))).run s' := by
    intro st' hst' tree s'
    have hs' : st'.dealer.seeds = (mergePriv D w (placePriv D u)).term := by rw [hst']; exact hseeds
    have hp' : st'.dealer.pairKeys = (mergePriv D w (placePriv D u)).pair := by rw [hst']; exact hpairs
    refine (deriveIdeal_bind_congr (X := {x : TopX C D // TopMatched D x}) (Dset := topDset D w) _ _
      (fun _ => simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl
          (topSignRound2 (namedOver D u) (realTopPart (namedOver D u) st' i J b tree)
            (realTopSearch (namedOver D u) st' b tree) st'.dealer.publicParam J i top b parts)) >>= fun values =>
        k (values, st')) s' fun z _ => ?_).trans ?_
    · exact deriveIdeal_bindingEvent_drop (enc := enc) hn hu st' hs' hp' i J b tree _ top parts z.1 _ z.2
    · rw [hs']
      exact deriveIdeal_F_drop (enc := enc) hn hu _ _ s'
  simp only [topFlagAnswerOver, topAnswerWith]
  split_ifs with h
  · simp only [simulateQ_pure, pure_bind]
    exact EvalDistEq.rfl
  · unfold Tsig.bottomOnce
    split
    · rename_i tree' _
      simp only [pure_bind]
      cases tree' with
      | none =>
        simp only [simulateQ_pure, pure_bind]
        exact EvalDistEq.rfl
      | some tree =>
        simp only [hRb, simulateQ_pure, bind_assoc, pure_bind]
        exact hmain st rfl tree s
    · simp only [hRb, pure_bind, bind_assoc]
      refine deriveIdeal_bind_congr (X := {x : TopX C D // TopMatched D x}) (Dset := topDset D w) _ _ _ s
        fun z _ => ?_
      rcases z with ⟨tree', s'⟩
      cases tree' with
      | none =>
        simp only [simulateQ_pure, pure_bind]
        exact EvalDistEq.rfl
      | some tree =>
        simp only [hRb, simulateQ_pure, bind_assoc, pure_bind]
        exact hmain { st with trees := Function.update st.trees b (some (some tree)) } rfl tree s'

/-- If the continuation ignores a top session's binding flag, omitting the flag preserves the
law of the output and log. -/
theorem deriveIdeal_flagAnswer_drop (hn : C.n ≤ 32) {w : SeedPriv C} (hu : TopPlaceholders D w u)
    (st : Tsig.SignerState C) (hseeds : st.dealer.seeds = (mergePriv D w (placePriv D u)).term)
    (hpairs : st.dealer.pairKeys = (mergePriv D w (placePriv D u)).pair) (top : GenTree)
    (request : TopRequest C) {α : Type}
    (k : TopSessionSpec C request × Tsig.SignerState C → OracleComp (DeriveSpec {x : TopX C D // TopMatched D x}) α)
    (s : DeriveState {x : TopX C D // TopMatched D x}) :
    (fun w => (w.1, w.2.log)) <$> (simulateQ (deriveIdealImpl (topDset D w))
        (simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl
          (topFlagAnswerOver (namedOver D u) D (realTopPart (namedOver D u)) (realTopSearch (namedOver D u))
            top st request)) >>= fun r => k (r.1.1, r.2))).run s =ᵈ
      (fun w => (w.1, w.2.log)) <$> (simulateQ (deriveIdealImpl (topDset D w))
        (simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl
          (topAnswerWith (namedOver D u) D (realTopPart (namedOver D u)) (realTopSearch (namedOver D u))
            top st request)) >>= k)).run s := by
  cases request with
  | round1 i J b =>
    refine EvalDistEq.of_eq ?_
    simp only [topFlagAnswerOver, simulateQ_map, bind_map_left]
  | round2 i J b parts => exact deriveIdeal_flagRound2_drop hn hu st hseeds hpairs top i J b parts k s

/-- An answer of a top session keeps the dealer of the state. -/
theorem topAnswerWith_dealer (evalPart : Tsig.SignerState C → C.Party → C.Quorum → Fin (2 ^ LAYER_HEIGHT) →
      Tsig.BottomTree → Tsig.Point → OracleComp (DeriveOverSpec (TopX C D)) Digest)
    (search : Tsig.SignerState C → Fin (2 ^ LAYER_HEIGHT) → Tsig.BottomTree → Digest →
      OracleComp (DeriveOverSpec (TopX C D)) (Option (Randomizer × Vector (Fin CHAIN_LENGTH) V)))
    (top : GenTree) (st : Tsig.SignerState C) (request : TopRequest C) :
    ∀ z ∈ support (topAnswerWith (namedOver D u) D evalPart search top st request), z.2.dealer = st.dealer := by
  intro z hz
  cases request <;> simp only [topAnswerWith] at hz <;> split_ifs at hz
  all_goals first
    | (rw [support_pure, Set.mem_singleton_iff] at hz; rw [hz])
    | (rw [mem_support_bind_iff] at hz
       obtain ⟨⟨tree, s⟩, hy, hz⟩ := hz
       have hdy := bottomOnce_dealer _ st _ _ hy
       rcases tree with _ | tree
       all_goals try (rw [mem_support_bind_iff] at hz; obtain ⟨_, -, hz⟩ := hz)
       all_goals (rw [support_pure, Set.mem_singleton_iff] at hz; rw [hz]; exact hdy))

end ThresholdLeanXmss.Dkg.TreeGeneration
