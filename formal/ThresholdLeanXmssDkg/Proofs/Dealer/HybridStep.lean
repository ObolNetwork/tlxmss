module

public import ThresholdLeanXmssDkg.Proofs.Dealer.HybridRequests

/-!
# Signing requests preserve the dealer hybrid invariant

From related states, a request has the same law on held keys and on the guarded dealer. Each
answer preserves the relation.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} (aes : Aes) (D : Coalition C)

/-- The oracle of `signAux` on the held keys `held` under the hidden streams, with the log of the
game. -/
def signAuxRequests (held : Held C) :
    QueryImpl (RequestSpec C) (StateT (SignSide C) (OracleComp (unifSpec + StreamWorld HashSpec C))) :=
  fun t => match t with
  | .inl request => StateT.mk fun s =>
      (fun x => (x.1, x.2, gameLogAfter D held.public s.2 request x.1)) <$>
        simulateQ (keyImpl (hiddenHash (romHash C aes) D).toHash held)
          ((signAux (hiddenHash (romHash C aes) D).toHash.lanes D).answer held.public s.1
            (.request request))
  | .inr request => StateT.mk fun s =>
      (fun x => (x.1, x.2, s.2)) <$>
        simulateQ (keyImpl (hiddenHash (romHash C aes) D).toHash held)
          ((signAux (hiddenHash (romHash C aes) D).toHash.lanes D).answer held.public s.1
            (.top request))

/-- The oracle of the dealer under the hidden streams, with the guards of `dkgReductionTop` on the
held state `pub` and the log of the game. A request that passes its guard is `Tsig.answer` and is
logged. A top request that passes its guard is `topAnswer` on the top tree `top`. -/
def dealerRequests (pub : HeldPublic C) (top : GenTree) :
    QueryImpl (RequestSpec C)
      (StateT (DealerSide C) (OracleComp (unifSpec + StreamWorld HashSpec C))) :=
  fun t => match t with
  | .inl request => StateT.mk fun s =>
      if requestGuard D pub request then
        (fun x => (x.1, x.2, s.2 ++ [⟨request, x.1⟩])) <$>
          Tsig.answer (hiddenHash (romHash C aes) D).toHash s.1 request
      else pure (noAnswer request, s)
  | .inr request => StateT.mk fun s =>
      if topGuard D pub request then
        (fun x => (x.1, x.2, s.2)) <$> topAnswer (hiddenHash (romHash C aes) D).toHash D top s.1 request
      else pure (noTopAnswer request, s)

/-- **The held state of the dealer**. Each honest operator holds the keys of the dealer, the
corrupt operators of the dealer are the coalition, and the held parameter and top tree are
the values of the dealer. -/
structure HeldDealer (held : Held C) (stD : Tsig.SignerState C) (top : GenTree) : Prop where
  keys : ∀ i, i ∉ D.1 → held.keys i = some (stD.dealer.keys i)
  corrupt : stD.corrupt = D.1
  seeds : gameSeeds D held.keys = stD.dealer.seeds
  param : heldParam D held.public = some stD.dealer.publicParam
  heldTop : heldTree D held.public .top = some top
  toTop : top.toTop = stD.dealer.top

/-- **The invariant of the hybrid game**. The held trees are settled values of `dealerTree` on
the values of the dealer, the kept opened values are settled, a kept tree is a held tree,
the logs are related, and each honest operator of a logged round 2 holds the bottom tree of
its leaf index. -/
def HybridGood (held : Held C) (stD : Tsig.SignerState C) (top : GenTree) (s : SignSide C)
    (w : World HashSpec C) : Prop :=
  Settled w (dealerTree (hiddenHash (romHash C aes) D).toHash stD.dealer.publicParam
    stD.dealer.seeds .top) top ∧
  (∀ b gen, heldTree D held.public (.bottom b) = some gen →
    Settled w (dealerTree (hiddenHash (romHash C aes) D).toHash stD.dealer.publicParam
      stD.dealer.seeds (.bottom b)) gen) ∧
  KeptSettled (hiddenHash (romHash C aes) D).toHash stD.dealer.seeds w s.1 ∧
  CachedHeld D held.public s.1 ∧
  LogRelated D s.1 s.2 ∧
  ∀ leafIndex message i, i ∈ Tsig.signersAt s.2 leafIndex message → i ∉ D.1 →
    (heldTree D held.public (.bottom (Tsig.treeOf leafIndex))).isSome

/-- A signing request uses the held keys and records the response in the signing log, with the
corresponding game log update. -/
theorem signAuxRequests_inl (held : Held C) (s : SignSide C) (request : Tsig.Request C) :
    ((signAuxRequests aes D held) (.inl request)).run s =
      (fun x => (x.1, { x.2 with log := x.2.log ++ [⟨request, x.1⟩] },
          gameLogAfter D held.public s.2 request x.1)) <$>
        simulateQ (keyImpl (hiddenHash (romHash C aes) D).toHash held)
          (signRequestAnswer (hiddenHash (romHash C aes) D).toHash.lanes D held.public s.1 request) := by
  simp only [signAuxRequests, StateT.run_mk, signAux, simulateQ_bind, simulateQ_pure,
    map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]

/-- A top-session request uses the held keys and leaves the game log unchanged. -/
theorem signAuxRequests_inr (held : Held C) (s : SignSide C) (request : TopRequest C) :
    ((signAuxRequests aes D held) (.inr request)).run s =
      (fun x => (x.1, x.2, s.2)) <$>
        simulateQ (keyImpl (hiddenHash (romHash C aes) D).toHash held)
          (topRequestAnswer (hiddenHash (romHash C aes) D).toHash.lanes D held.public s.1 request) :=
  rfl

variable {aes D}

/-- On the held keys of the dealer, each request to `signAux`, with its state mapped by
`hybridStateOf`, and the request to the guarded dealer have one law in each context, from
each state and world with `HybridGood`. -/
theorem hybridStep_lawEq {held : Held C} {stD : Tsig.SignerState C} {top : GenTree}
    (h : HeldDealer D held stD top) (t : (RequestSpec C).Domain) (s : SignSide C) :
    LawEq (HybridGood aes D held stD top s)
      ((fun p => (p.1, hybridStateOf stD p.2)) <$> ((signAuxRequests aes D held) t).run s)
      (((dealerRequests aes D held.public top) t).run (hybridStateOf stD s)) := by
  set H := (hiddenHash (romHash C aes) D).toHash
  have param : (heldParam D held.public).isSome := by simp [h.param]
  have heldTop : (heldTree D held.public .top).isSome := by simp [h.heldTop]
  have pureFact : ∀ {α : Type} {x y : OracleComp (unifSpec + StreamWorld HashSpec C) α},
      (CachedHeld D held.public s.1 → LawEq (HybridGood aes D held stD top s) x y) →
        LawEq (HybridGood aes D held stD top s) x y :=
    fun hxy β k w q hw => hxy hw.2.2.2.1 β k w q hw
  rcases t with request | request
  · rw [signAuxRequests_inl]
    simp only [dealerRequests, StateT.run_mk, hybridStateOf, Functor.map_map]
    by_cases guard : requestGuard D held.public request
    · simp only [gameLogAfter, guard, ite_true]
      have answer : LawEq (HybridGood aes D held stD top s)
          ((fun x => (x.1, dealerStateOf stD x.2)) <$>
            simulateQ (keyImpl H held) (signRequestAnswer H.lanes D held.public s.1 request))
          (Tsig.answer H (dealerStateOf stD s.1) request) := by
        cases request with
        | corrupt i => exact absurd guard id
        | round1 i J leafIndex message =>
          exact LawEq.of_eq (signRequestAnswer_round1_eq_answer _ held D stD h.keys h.corrupt s.1 i
            J leafIndex message)
        | tree b =>
          obtain ⟨gen, hgen⟩ := Option.isSome_iff_exists.1 guard.2.2
          exact lawEq_of_imp (signRequestAnswer_lawEq aes D held stD s.1 (.tree b)
            (fun _ e => by cases e) top gen h.keys h.corrupt h.seeds h.param
            h.heldTop hgen h.toTop) fun w hw => ⟨⟨hw.1, hw.2.1 b gen hgen⟩, hw.2.2.1⟩
        | round2 i J leafIndex message parts =>
          obtain ⟨gen, hgen⟩ := Option.isSome_iff_exists.1 guard.2.2.2
          exact lawEq_of_imp (signRequestAnswer_lawEq aes D held stD s.1
            (.round2 i J leafIndex message parts) (fun _ e => by cases e) top gen h.keys h.corrupt
            h.seeds h.param h.heldTop hgen h.toTop)
            fun w hw => ⟨⟨hw.1, hw.2.1 _ gen hgen⟩, hw.2.2.1⟩
      have h₂ := LawEq.bind_left answer fun x =>
        (pure (x.1, x.2, s.2 ++ [⟨request, x.1⟩]) :
          OracleComp (unifSpec + StreamWorld HashSpec C) (Tsig.OperatorSpec C request × DealerSide C))
      simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind] at h₂ ⊢
      exact h₂
    · simp only [guard, ite_false]
      refine pureFact fun cached => LawEq.of_eq ?_
      rw [signRequestAnswer_of_not_guard H.lanes D s.1 request cached param heldTop guard]
      simp [gameLogAfter, guard, dealerStateOf]
  · rw [signAuxRequests_inr]
    simp only [dealerRequests, StateT.run_mk, hybridStateOf, Functor.map_map]
    by_cases guard : topGuard D held.public request
    · simp only [guard, ite_true]
      have hb : (heldTree D held.public (.bottom (topRequestTree request))).isSome := by
        cases request <;> exact guard.2.2.2
      obtain ⟨gen, hgen⟩ := Option.isSome_iff_exists.1 hb
      have answer := lawEq_of_imp (topRequestAnswer_lawEq aes D held stD s.1 request top gen h.keys
        h.seeds h.param h.heldTop hgen h.toTop) (good := HybridGood aes D held stD top s)
        fun w hw => ⟨hw.1, hw.2.1 _ gen hgen⟩
      have h₂ := LawEq.bind_left answer fun x =>
        (pure (x.1, x.2, s.2) :
          OracleComp (unifSpec + StreamWorld HashSpec C) (TopSessionSpec C request × DealerSide C))
      simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind] at h₂ ⊢
      exact h₂
    · simp only [guard, ite_false]
      refine pureFact fun cached => LawEq.of_eq ?_
      rw [topRequestAnswer_of_not_guard H.lanes D s.1 request cached param heldTop guard]
      simp

private theorem mem_support_run_map {α β : Type} (φ : α → β)
    (oa : OracleComp (unifSpec + StreamWorld HashSpec C) α) (w : World HashSpec C)
    (p : β × World HashSpec C) (hp : p ∈ support ((simulateQ worldImpl (φ <$> oa)).run w)) :
    ∃ q ∈ support ((simulateQ worldImpl oa).run w), p = (φ q.1, q.2) := by
  rw [simulateQ_map, StateT.run_map, support_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  exact ⟨q, hq, rfl⟩

private theorem mem_support_of_run {α : Type} {oa : OracleComp (unifSpec + StreamWorld HashSpec C) α}
    {w : World HashSpec C} {q : α × World HashSpec C}
    (hq : q ∈ support ((simulateQ worldImpl oa).run w)) : q.1 ∈ support oa :=
  support_simulateQ_run'_subset worldImpl oa w (by rw [StateT.run'_eq, support_map]; exact ⟨q, hq, rfl⟩)

/-- **The invariant of the hybrid game is kept** by each request to `signAux` on the held keys of
the dealer. -/
theorem hybridKeep {held : Held C} {stD : Tsig.SignerState C} {top : GenTree}
    (h : HeldDealer D held stD top) (t : (RequestSpec C).Domain) (s : SignSide C)
    (w : World HashSpec C) (hw : HybridGood aes D held stD top s w)
    (p : (((RequestSpec C).Range t) × SignSide C) × World HashSpec C)
    (hp : p ∈ support ((simulateQ worldImpl (((signAuxRequests aes D held) t).run s)).run w)) :
    HybridGood aes D held stD top p.1.2 p.2 := by
  set H := (hiddenHash (romHash C aes) D).toHash
  obtain ⟨hTop, hBottom, hKept, hCached, hLog, hSigners⟩ := hw
  have param : (heldParam D held.public).isSome := by simp [h.param]
  have heldTop : (heldTree D held.public .top).isSome := by simp [h.heldTop]
  rcases t with request | request
  · rw [signAuxRequests_inl] at hp
    obtain ⟨q, hq, rfl⟩ := mem_support_run_map _ _ _ _ hp
    have le := run_support_le _ w q hq
    have hsupp : q.1 ∈ support (signRequestAnswer H.lanes D held.public s.1 request) :=
      support_simulateQ_subset (keyImpl H held) _ (mem_support_of_run hq)
    have hkept := always_signRequestAnswer_keptSettled H D held stD s.1 request top h.keys h.seeds
      h.param h.heldTop hTop hKept w le_rfl q hq
    obtain ⟨hlogEq, htrees⟩ := support_signRequestAnswer H.lanes D held.public s.1 request q.1 hsupp
    refine ⟨hTop.mono le, fun b gen hb => (hBottom b gen hb).mono le,
      fun b t ρ hb => (hkept b t ρ hb).mono le, fun b hb => (htrees b hb).elim (hCached b) id, ?_, ?_⟩
    · by_cases guard : requestGuard D held.public request
      · simp only [gameLogAfter, guard, ite_true, hlogEq]
        exact logRelated_append D s.1 q.1.2 s.2 _ hLog
      · have e := signRequestAnswer_of_not_guard H.lanes D s.1 request hCached param heldTop guard
        rw [e, support_pure, Set.mem_singleton_iff] at hsupp
        simp only [gameLogAfter, guard, ite_false, hsupp]
        intro leafIndex message
        simp only [releasedAt, signersAt_append_noAnswer]
        exact hLog leafIndex message
    · intro leafIndex message i hi hiD
      by_cases guard : requestGuard D held.public request
      · simp only [gameLogAfter, guard, ite_true, Tsig.signersAt, List.filterMap_append,
          List.toFinset_append, Finset.mem_union] at hi
        rcases hi with hi | hi
        · exact hSigners leafIndex message i hi hiD
        · cases request with
          | corrupt j => exact absurd guard id
          | tree b => simp [Tsig.signerOf] at hi
          | round1 j J leafIndex' message' => simp [Tsig.signerOf] at hi
          | round2 j J leafIndex' message' parts =>
            simp only [Tsig.signerOf, List.filterMap_cons, List.filterMap_nil] at hi
            split_ifs at hi with hc
            · obtain ⟨-, rfl, -⟩ := hc
              exact guard.2.2.2
            · simp at hi
      · simp only [gameLogAfter, guard, ite_false] at hi
        exact hSigners leafIndex message i hi hiD
  · rw [signAuxRequests_inr] at hp
    obtain ⟨q, hq, rfl⟩ := mem_support_run_map _ _ _ _ hp
    have le := run_support_le _ w q hq
    have hsupp : q.1 ∈ support (topRequestAnswer H.lanes D held.public s.1 request) :=
      support_simulateQ_subset (keyImpl H held) _ (mem_support_of_run hq)
    have hkept := always_topRequestAnswer_keptSettled H D held stD s.1 request top h.keys h.seeds
      h.param h.heldTop hTop hKept w le_rfl q hq
    obtain ⟨hlogEq, htrees⟩ := support_topRequestAnswer H.lanes D held.public s.1 request q.1 hsupp
    refine ⟨hTop.mono le, fun b gen hb => (hBottom b gen hb).mono le,
      fun b t ρ hb => (hkept b t ρ hb).mono le, fun b hb => (htrees b hb).elim (hCached b) id,
      fun leafIndex message => ?_, hSigners⟩
    simp only [releasedAt, hlogEq]
    exact hLog leafIndex message

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing
