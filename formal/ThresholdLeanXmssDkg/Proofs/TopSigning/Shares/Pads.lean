module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Shares.Read

/-!
# The pads read from the pad cells

`TopParts.readPads` reads the pad cell of `lazyPart` for each pad of an honest operator but the last,
and draws each other pad.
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

variable {X : Type} [DecidableEq X] {Dset : Set HashInput} {enc : X → HashInput} {p : X → Prop}
  {G : DeriveState {x // p x} → Prop}

/-- An unused term call at a cell or at a byte input outside `Dset` is no call. -/
private theorem LawEqOn.drop_cellCall (oa : OracleComp (DeriveOverSpec X) Digest) (q : HashInput ⊕ {x // p x})
    (hoa : simulateQ (deriveRestrictImpl enc p) (simulateQ deriveOverImpl oa) = cellCall _ q)
    (hq : ∀ b, q = .inl b → b ∉ Dset) {β : Type} (ob : OracleComp (DeriveOverSpec X) β) :
    LawEqOn Dset enc p G (oa >>= fun _ => ob) ob := by
  intro γ k s _
  have e : (world Dset enc p ((oa >>= fun _ => ob) >>= k)).run s =
      (simulateQ (deriveIdealImpl Dset) (cellCall _ q)).run s >>= fun z =>
        (world Dset enc p (ob >>= k)).run z.2 := by
    simp only [world, bind_assoc, simulateQ_bind, hoa, StateT.run_bind]
  rw [e]
  exact deriveIdeal_cellCall_drop_any q hq _ s

/-- Two continuations with equal laws in each context on the states `H a` after each result `a`
of a first step, where each run of the first step from `G` ends in `H` of its result. -/
private theorem LawEqOn.bind_right_dep {α β : Type} {H : α → DeriveState {x // p x} → Prop}
    (oa : OracleComp (DeriveOverSpec X) α) {f g : α → OracleComp (DeriveOverSpec X) β}
    (hH : ∀ s, G s → ∀ z ∈ support ((world Dset enc p oa).run s), H z.1 z.2)
    (h : ∀ a, LawEqOn Dset enc p (H a) (f a) (g a)) :
    LawEqOn Dset enc p G (oa >>= f) (oa >>= g) := by
  intro γ k s hs
  rw [bind_assoc, bind_assoc, world_run_bind, world_run_bind, map_bind, map_bind]
  exact EvalDistEq.bind_congr_of_support _ fun z hz => h z.1 γ k z.2 (hH s hs z hz)

/-- A term call at a cell is a read of the value that it leaves, from each extension of its end
state. -/
private theorem world_cellCall_read (oa : OracleComp (DeriveOverSpec X) Digest) (y : {x // p x})
    (hoa : simulateQ (deriveRestrictImpl enc p) (simulateQ deriveOverImpl oa) = cellCall _ (.inr y))
    (s : DeriveState {x // p x}) :
    ∀ z ∈ support ((world Dset enc p oa).run s), ∀ s', DeriveExtends z.2 s' →
      (world Dset enc p oa).run s' = pure (z.1, s') := by
  have e : ∀ s : DeriveState {x // p x}, (world Dset enc p oa).run s =
      (fun r => (lowHalf r.1, { s with table := r.2 })) <$>
        (({x // p x} →ₒ HashOutput).randomOracle y).run s.table := by
    intro s
    simp only [world, hoa, cellCall, simulateQ_map, simulateQ_query, OracleQuery.cont_query,
      OracleQuery.input_query, id_map, StateT.run_map, deriveIdealImpl, StateT.run_mk, Functor.map_map]
  intro z hz s' hs'
  rw [e, support_map] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  have hy : s'.table y = some r.1 := hs'.2 y r.1 (randomOracle_run_mem y s.table hr)
  rw [e, randomOracle.run_eq, hy]
  rfl

end World

variable {C : Committee}

private theorem dealer_keys_pairKey_congr {d₁ d₂ : Tsig.Dealer C} (h : d₁.pairKeys = d₂.pairKeys) (i j : C.Party) :
    (d₁.keys i).pairKey j = (d₂.keys i).pairKey j := by
  simp only [Tsig.Dealer.keys, h]

/-- Each honest quorum operator occurs once in the list. -/
theorem honestSigners_nodup (D : Coalition C) (J : C.Quorum) : (honestSigners D J).Nodup :=
  (List.nodup_finRange C.n).filter _

/-- In a list without duplicates, every operator before the last differs from the last operator.
-/
theorem ne_last_of_mem_dropLast {l : List C.Party} (hl : l.Nodup) {last i : C.Party}
    (hlast : l.getLast? = some last) (hi : i ∈ l.dropLast) : i ≠ last := by
  have hne : l ≠ [] := by rintro rfl; simp at hlast
  have e : l.getLast hne = last := by
    rw [List.getLast?_eq_some_getLast hne] at hlast; exact Option.some.inj hlast
  rw [← List.dropLast_concat_getLast hne, e] at hl
  rintro rfl
  exact (List.nodup_append.1 hl).2.2 i hi i (List.mem_singleton_self _) rfl

section Pads

variable {ι : Type} {hs : OracleSpec ι} (hash : Tsig.Hash C (OracleComp (unifSpec + hs)))
  (D : Coalition C) (forgerHash : QueryImpl (unifSpec + HashSpec) (OracleComp (unifSpec + hs)))

/-- The pad `(b, J, c, i)` read from its cell of `lazyPart` for an honest operator `i` of `J` but the
last, and a uniform value for each other index. -/
def padRead (dealer : Tsig.Dealer C) : CellPadIndex C → OracleComp (unifSpec + hs) Digest
  | (b, J, c, i) =>
    match (honestSigners D J).getLast? with
    | some last =>
        if i ∈ (honestSigners D J).dropLast then
          hash.mask ((dealer.keys i).pairKey last) (padPoint b c) ⟨0, 0, 1, 0⟩ J
        else Tsig.lanes2 <$> (liftM ($ᵗ BitVec 128 : ProbComp _) : OracleComp (unifSpec + hs) _)
    | none => Tsig.lanes2 <$> (liftM ($ᵗ BitVec 128 : ProbComp _) : OracleComp (unifSpec + hs) _)

/-- The pads of the indices of `l` read one by one into `acc`. -/
def readPadsFrom (dealer : Tsig.Dealer C) :
    List (CellPadIndex C) → (CellPadIndex C → Digest) → OracleComp (unifSpec + hs) (CellPadIndex C → Digest)
  | [], acc => pure acc
  | idx :: l, acc => do
      let r ← padRead hash D dealer idx
      readPadsFrom dealer l (Function.update acc idx r)

/-- The pads of all indices read one by one. -/
def readPads (dealer : Tsig.Dealer C) : OracleComp (unifSpec + hs) (CellPadIndex C → Digest) :=
  readPadsFrom hash D dealer (Finset.univ : Finset (CellPadIndex C)).toList fun _ => ⟨0, 0⟩

/-- `lazyCallBody` with the pads of `readPads`. -/
private def readLazyBody (B : TopForger HashSpec C) :=
  flagCallBodyOver hash D forgerHash
    (fun dealer => do
      let top ← dealerTree hash dealer.publicParam dealer.seeds .top
      let pads ← readPads hash D dealer
      pure (top, pads))
    (fun _ => topFlagAnswerOver hash D (lazyPart hash D) (realTopSearch hash)) B

/-- `simCallBody` with the pads of `readPads`. -/
def readSimBody (B : TopForger HashSpec C) :=
  flagCallBodyOver hash D forgerHash
    (fun dealer => do
      let top ← dealerTree hash dealer.publicParam dealer.seeds .top
      let pads ← readPads hash D dealer
      pure (top, pads))
    (fun pads => topFlagAnswerOver hash D (simPart hash D pads) (realTopSearch hash)) B

end Pads

variable {D : Coalition C} {u : {n : KeyName C // Hidden D n} → Seed} {w : SeedPriv C}
  {enc : TopX C D → HashInput}

/-- The pair key of an honest operator but the last with the last honest operator is the merged key
of their hidden pair. -/
private theorem padKey {dealer : Tsig.Dealer C} (hd : dealer.pairKeys = (mergePriv D w (placePriv D u)).pair)
    {J : C.Quorum} {last i : C.Party} (hlast : (honestSigners D J).getLast? = some last)
    (hi : i ∈ (honestSigners D J).dropLast) :
    ∃ (h : i ≠ last) (_ : Hidden D (.pair (C.pairOf i last h))),
      (dealer.keys i).pairKey last = (mergePriv D w (placePriv D u)).pair (C.pairOf i last h) := by
  have hil := ne_last_of_mem_dropLast (honestSigners_nodup D J) hlast hi
  have hiD : i ∉ D.1 := by
    have := List.dropLast_subset _ hi
    simp only [honestSigners, List.mem_filter, decide_eq_true_eq] at this
    exact this.2.2
  have hlD : last ∉ D.1 := by
    have := List.mem_of_getLast? hlast
    simp only [honestSigners, List.mem_filter, decide_eq_true_eq] at this
    exact this.2.2
  exact ⟨hil, (hidden_pairOf D hil hiD).2 hlD, by simp only [Tsig.Dealer.keys, Ne.symm hil, ↓reduceDIte, hd]⟩

/-- The mask cell of an honest operator but the last with the last honest operator is a matched cell
at its point, message and quorum. -/
theorem padMaskCell (hu : TopPlaceholders D w u) {dealer : Tsig.Dealer C}
    (hd : dealer.pairKeys = (mergePriv D w (placePriv D u)).pair) {J : C.Quorum} {last i : C.Party}
    (hlast : (honestSigners D J).getLast? = some last) (hi : i ∈ (honestSigners D J).dropLast)
    (x : Tsig.Point) (message : Message) :
    ∃ y, maskCell D u enc ((dealer.keys i).pairKey last) x message J = .inr y ∧ y.1.2 = .inr (x, message, J) := by
  obtain ⟨_, hp, ek⟩ := padKey hd hlast hi
  rw [ek, maskCell_hidden hu _ hp]
  exact ⟨_, rfl, rfl⟩

/-- The pad cell of an honest operator but the last is its matched mask cell. -/
private theorem padMask_restrict (hu : TopPlaceholders D w u) {dealer : Tsig.Dealer C}
    (hd : dealer.pairKeys = (mergePriv D w (placePriv D u)).pair) {J : C.Quorum} {last i : C.Party}
    (hlast : (honestSigners D J).getLast? = some last) (hi : i ∈ (honestSigners D J).dropLast)
    (x : Tsig.Point) (message : Message) :
    ∃ y, simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl
      ((namedOver D u).mask ((dealer.keys i).pairKey last) x message J)) = cellCall _ (.inr y) := by
  obtain ⟨y, hy, -⟩ := padMaskCell (enc := enc) hu hd hlast hi x message
  exact ⟨y, by rw [namedOver_mask_restrict, hy]⟩

/-- With one operator fixed, its pair identifies the other operator. -/
theorem pairOf_left_injective {i i' j : C.Party} (h : i ≠ j) (h' : i' ≠ j)
    (e : C.pairOf i j h = C.pairOf i' j h') : i = i' := by
  unfold Committee.pairOf at e
  split_ifs at e <;> simp only [Subtype.mk.injEq, Prod.mk.injEq] at e <;>
    first | exact e.1 | exact e.2 | exact absurd e.1 h | exact absurd e.1.symm h'

/-- **Two pad indices of `readPads` with one pad cell are one index.** The cell has the pair of the
operator with the last honest operator, the top key, the chain position and the quorum. -/
theorem padCell_injective (hu : TopPlaceholders D w u) {dealer : Tsig.Dealer C}
    (hd : dealer.pairKeys = (mergePriv D w (placePriv D u)).pair) {b b' : Fin (2 ^ LAYER_HEIGHT)}
    {J J' : C.Quorum} {c c' : Option (Fin V × Fin CHAIN_LENGTH)} {i i' last last' : C.Party}
    (hlast : (honestSigners D J).getLast? = some last) (hi : i ∈ (honestSigners D J).dropLast)
    (hlast' : (honestSigners D J').getLast? = some last') (hi' : i' ∈ (honestSigners D J').dropLast)
    (e : maskCell D u enc ((dealer.keys i).pairKey last) (padPoint b c) ⟨0, 0, 1, 0⟩ J =
      maskCell D u enc ((dealer.keys i').pairKey last') (padPoint b' c') ⟨0, 0, 1, 0⟩ J') :
    (b, J, c, i) = (b', J', c', i') := by
  obtain ⟨hil, hp, ek⟩ := padKey hd hlast hi
  obtain ⟨hil', hp', ek'⟩ := padKey hd hlast' hi'
  rw [ek, ek', maskCell_hidden hu _ hp, maskCell_hidden hu _ hp'] at e
  have e2 := congrArg (fun y : {x : TopX C D // TopMatched D x} => y.1) (Sum.inr.inj e)
  simp only [Prod.mk.injEq, Subtype.mk.injEq, KeyName.pair.injEq, Sum.inr.injEq] at e2
  obtain ⟨hpair, hx, -, hJ⟩ := e2
  subst hJ
  have hl : last = last' := Option.some.inj (hlast.symm.trans hlast')
  subst hl
  have hii : i = i' := pairOf_left_injective hil hil' hpair
  have hc : c = c' := by rw [← pointCell_padPoint b c, hx, pointCell_padPoint]
  subst hii hc
  have hb : b = b' := by
    rcases c with _ | ⟨l, mu⟩ <;> simp only [padPoint, Tsig.Point.randomizer.injEq, Tsig.Point.chain.injEq] at hx <;>
      exact topKey_injective (by simpa [topKey] using hx)
  rw [hb]

/-- An unused `padRead` is no read. -/
private theorem lawEq_drop_padRead (hu : TopPlaceholders D w u) {dealer : Tsig.Dealer C}
    (hd : dealer.pairKeys = (mergePriv D w (placePriv D u)).pair) (idx : CellPadIndex C) {β : Type}
    (ob : OracleComp (DeriveOverSpec (TopX C D)) β) :
    LawEq (topDset D w) enc (TopMatched D) (padRead (namedOver D u) D dealer idx >>= fun _ => ob) ob := by
  have hdraw : LawEq (topDset D w) enc (TopMatched D)
      ((Tsig.lanes2 <$> (liftM ($ᵗ BitVec 128 : ProbComp _) : OracleComp (DeriveOverSpec (TopX C D)) _)) >>=
        fun _ => ob) ob := by
    refine LawEqOn.drop_keep _ _ fun s z hz => ?_
    simp only [world, simulateQ_map, restrictOver_liftM, StateT.run_map, support_map, Set.mem_image] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    exact deriveIdeal_liftM_keeps _ s y hy
  obtain ⟨b, J, c, i⟩ := idx
  rcases hlast : (honestSigners D J).getLast? with _ | last
  · simp only [padRead, hlast]
    exact hdraw
  · by_cases hi : i ∈ (honestSigners D J).dropLast
    · simp only [padRead, hlast, hi, ite_true]
      obtain ⟨y, hy⟩ := padMask_restrict (enc := enc) hu hd hlast hi (padPoint b c) ⟨0, 0, 1, 0⟩
      exact LawEqOn.drop_cellCall _ _ hy (fun _ h => by cases h) ob
    · simp only [padRead, hlast, hi, ite_false]
      exact hdraw

/-- Unused reads of pads are no reads. -/
private theorem lawEq_drop_readPadsFrom (hu : TopPlaceholders D w u) {dealer : Tsig.Dealer C}
    (hd : dealer.pairKeys = (mergePriv D w (placePriv D u)).pair) {β : Type}
    (ob : OracleComp (DeriveOverSpec (TopX C D)) β) :
    ∀ (l : List (CellPadIndex C)) (acc : CellPadIndex C → Digest),
      LawEq (topDset D w) enc (TopMatched D) (readPadsFrom (namedOver D u) D dealer l acc >>= fun _ => ob) ob
  | [], acc => by
    simp only [readPadsFrom, pure_bind]
    exact LawEqOn.refl _
  | idx :: l, acc => by
    simp only [readPadsFrom, bind_assoc]
    exact (LawEq.bind_right _ fun r _ => lawEq_drop_readPadsFrom hu hd ob l _).trans
      (lawEq_drop_padRead hu hd idx ob)

/-- After the reads of the pads of `l` into `acc`, the states hold the pads, if the states before
hold the pads of the valid indices outside `l`. -/
private theorem readPadsFrom_padsHeld (hu : TopPlaceholders D w u) {dealer : Tsig.Dealer C}
    (hd : dealer.pairKeys = (mergePriv D w (placePriv D u)).pair) :
    ∀ (l : List (CellPadIndex C)) (acc : CellPadIndex C → Digest) (s : DeriveState {x // TopMatched D x}),
      l.Nodup →
      (∀ s', DeriveExtends s s' → ∀ (J : C.Quorum) (last : C.Party), (honestSigners D J).getLast? = some last →
        ∀ i ∈ (honestSigners D J).dropLast, ∀ b c, (b, J, c, i) ∉ l →
          (world (topDset D w) enc (TopMatched D)
            ((namedOver D u).mask ((dealer.keys i).pairKey last) (padPoint b c) ⟨0, 0, 1, 0⟩ J)).run s' =
            pure (acc (b, J, c, i), s')) →
      ∀ z ∈ support ((world (topDset D w) enc (TopMatched D)
        (readPadsFrom (namedOver D u) D dealer l acc)).run s), PadsHeld D u w enc z.1 z.2
  | [], acc, s, _, hinv => by
    intro z hz
    simp only [readPadsFrom, world, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    intro s' hs' dealer' hd' J last hlast i hi b c
    rw [dealer_keys_pairKey_congr (hd'.trans hd.symm)]
    exact hinv s' hs' J last hlast i hi b c List.not_mem_nil
  | idx :: l, acc, s, hnd, hinv => by
    intro z hz
    simp only [readPadsFrom, world_run_bind, support_bind, Set.mem_iUnion, exists_prop] at hz
    obtain ⟨z₁, hz₁, hz⟩ := hz
    refine readPadsFrom_padsHeld hu hd l _ z₁.2 (List.nodup_cons.1 hnd).2 ?_ z hz
    intro s' hs' J last hlast i hi b c hnot
    by_cases e : (b, J, c, i) = idx
    · subst e
      obtain ⟨y, hy⟩ := padMask_restrict (enc := enc) hu hd hlast hi (padPoint b c) ⟨0, 0, 1, 0⟩
      have hread : padRead (namedOver D u) D dealer (b, J, c, i) =
          (namedOver D u).mask ((dealer.keys i).pairKey last) (padPoint b c) ⟨0, 0, 1, 0⟩ J := by
        simp only [padRead, hlast, hi, ite_true]
      rw [hread] at hz₁
      rw [Function.update_self]
      exact world_cellCall_read _ y hy s z₁ hz₁ s' hs'
    · rw [Function.update_of_ne e]
      have hnot' : (b, J, c, i) ∉ idx :: l := by
        simp only [List.mem_cons, not_or]; exact ⟨e, hnot⟩
      exact hinv s' (deriveExtends_trans (world_run_extends _ s z₁ hz₁) hs') J last hlast i hi b c hnot'

/-- After `readPads`, the states hold the pads. -/
private theorem readPads_padsHeld (hu : TopPlaceholders D w u) {dealer : Tsig.Dealer C}
    (hd : dealer.pairKeys = (mergePriv D w (placePriv D u)).pair) (s : DeriveState {x // TopMatched D x}) :
    ∀ z ∈ support ((world (topDset D w) enc (TopMatched D) (readPads (namedOver D u) D dealer)).run s),
      PadsHeld D u w enc z.1 z.2 :=
  readPadsFrom_padsHeld hu hd _ _ s (Finset.nodup_toList _)
    fun _ _ _ _ _ _ _ _ _ hnot => absurd (Finset.mem_toList.2 (Finset.mem_univ _)) hnot

/-- **The unused pads of `lazyCallBody` and of `readLazyBody` are no calls.** -/
private theorem lazyCallBody_lawEq_readLazyBody (hu : TopPlaceholders D w u) (B : TopForger HashSpec C)
    (publicParam : BitVec 128) :
    LawEq (topDset D w) enc (TopMatched D)
      (lazyCallBody (namedOver D u) D forgerOver B publicParam (mergePriv D w (placePriv D u)).term
        (mergePriv D w (placePriv D u)).pair)
      (readLazyBody (namedOver D u) D forgerOver B publicParam (mergePriv D w (placePriv D u)).term
        (mergePriv D w (placePriv D u)).pair) := by
  unfold lazyCallBody readLazyBody readPads flagCallBodyOver flagCallRunOver
  simp only [bind_assoc, pure_bind]
  refine LawEq.bind_right _ fun top _ => ?_
  refine LawEq.bind_right _ fun t _ => ?_
  have hkeep : ∀ s, ∀ z ∈ support ((world (topDset D w) enc (TopMatched D)
      (samplePads : OracleComp (DeriveOverSpec (TopX C D)) (CellPadIndex C → Digest))).run s), z.2 = s := by
    intro s z hz
    simp only [world, samplePads, simulateQ_map, restrictOver_liftM, StateT.run_map, support_map,
      Set.mem_image] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    exact deriveIdeal_liftM_keeps _ s y hy
  exact (LawEqOn.drop_keep _ _ hkeep).trans (lawEq_drop_readPadsFrom hu rfl _ _ _).symm

/-- **The lazy pads are the read pads.** `readLazyBody` and `readSimBody` have equal laws in each
context, because after `readPads` the states hold the pads. -/
private theorem readLazyBody_lawEq_readSimBody (hn : C.n ≤ 32) (hu : TopPlaceholders D w u)
    (B : TopForger HashSpec C) (publicParam : BitVec 128) :
    LawEq (topDset D w) enc (TopMatched D)
      (readLazyBody (namedOver D u) D forgerOver B publicParam (mergePriv D w (placePriv D u)).term
        (mergePriv D w (placePriv D u)).pair)
      (readSimBody (namedOver D u) D forgerOver B publicParam (mergePriv D w (placePriv D u)).term
        (mergePriv D w (placePriv D u)).pair) := by
  unfold readLazyBody readSimBody flagCallBodyOver flagCallRunOver
  simp only [bind_assoc, pure_bind]
  refine LawEq.bind_right _ fun top _ => ?_
  refine LawEq.bind_right _ fun t _ => ?_
  refine LawEqOn.bind_right_dep (H := fun pads s => PadsHeld D u w enc pads s) _
    (fun s _ => readPads_padsHeld hu rfl s) fun pads => ?_
  refine LawEqOn.bind_left ?_ _
  simp only [StateT.run_bind, WriterT.run_bind', run_lift_layers, bind_map_left]
  refine LawEqOn.bind_right (runClosed_padsHeld pads) _ fun y hy => ?_
  exact (lazyRun_lawEq_simRun hn t pads _ _ _ ((namedOver_corruptCoalition _ ⟨rfl, rfl⟩).2 y hy)).map _

variable (D) in
/-- **Uniform pads** can be read from distinct fresh cells in the ideal table within the quorum
encoding limit. Starting from the initial state, no other step reads those cells, so the win and
log have the same law as with sampled pads. -/
def PadsReadLaw (Th : HashInput → HashOutput) : Prop :=
  C.n ≤ 32 → ∀ (B : TopForger HashSpec C) (publicParam : BitVec 128) (w v : SeedPriv C)
    (u : {n : KeyName C // Hidden D n} → Seed), TopPlaceholders D w u → TopGood D w v →
    (fun z => (z.1.2.1, z.2.log)) <$> (simulateQ (deriveIdealImpl (topDset D w))
        (simulateQ (deriveRestrictImpl (topEnc D v) (TopMatched D)) (simulateQ deriveOverImpl
          (readSimBody (namedOver D u) D forgerOver B publicParam
            (mergePriv D w (placePriv D u)).term (mergePriv D w (placePriv D u)).pair)))).run
        ⟨baseCache Th, ∅, []⟩ =ᵈ
      (fun z => (z.1.2.1, z.2.log)) <$> (simulateQ (deriveIdealImpl (topDset D w))
        (simulateQ (deriveRestrictImpl (topEnc D v) (TopMatched D)) (simulateQ deriveOverImpl
          (simCallBody (namedOver D u) D forgerOver B publicParam
            (mergePriv D w (placePriv D u)).term (mergePriv D w (placePriv D u)).pair)))).run
        ⟨baseCache Th, ∅, []⟩

/-- `PadsLazyLaw` from `PadsReadLaw`. -/
private theorem padsLazyLaw_of_padsReadLaw {Th : HashInput → HashOutput} (h : PadsReadLaw D Th) : PadsLazyLaw D Th := by
  intro hn B publicParam w v u hu hg
  refine (h hn B publicParam w v u hu hg).symm.trans ?_
  have e := ((lazyCallBody_lawEq_readLazyBody (enc := topEnc D v) hu B publicParam).trans
    (readLazyBody_lawEq_readSimBody hn hu B publicParam)).symm _ pure ⟨baseCache Th, ∅, []⟩ trivial
  simp only [bind_pure] at e
  have e' := e.map fun p => (p.1.2.1, p.2)
  simp only [Functor.map_map] at e'
  exact e'

/-- **The top session claim from the two steps and the joint identity**, within the quorum
encoding limit. -/
theorem topSessionEmulation_of_padsReadLaw (Th : HashInput → HashOutput) (hn : C.n ≤ 32)
    (hpads : ∀ D : Coalition C, PadsReadLaw D Th) (hmask : ∀ D : Coalition C, MaskPadsLaw D Th)
    (joint : TopJointIdentity (C := C) Th) : topSessionEmulation (C := C) Th :=
  topSessionEmulation_of_realPartsLaw Th hn
    (fun D => realPartsLaw_of_simPartsLaw (simPartsLaw_of_lazy (padsLazyLaw_of_padsReadLaw (hpads D)) (hmask D)))
    joint

end ThresholdLeanXmss.Dkg.TreeGeneration.TopParts
