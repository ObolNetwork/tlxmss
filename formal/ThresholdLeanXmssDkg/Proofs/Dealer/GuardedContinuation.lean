module

public import ThresholdLeanXmssDkg.Proofs.Dealer.HybridCeremony

/-!
# The ideal continuation with a guarded dealer

When the honest operators hold dealer keys and the state invariant holds, the signing oracle
with its log and the guarded dealer give the same law to the rest of the ideal process.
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

variable {C : Committee} {E : Type}

section Programs

variable {ι : Type} {hs : OracleSpec ι} (lanes : Array UInt64 → OracleComp (unifSpec + hs) Lanes4)
  (D : Coalition C) {pub : HeldPublic C}

/-- A kept tree of `signAux` is a held bottom tree under a held top tree. -/
def CachedTop (D : Coalition C) (pub : HeldPublic C) (st : SignState C) : Prop :=
  ∀ b, (st.trees b).isSome → (heldTree D pub .top).isSome ∧ (heldTree D pub (.bottom b)).isSome

private theorem signBottomOnce_of_miss (st : SignState C) (b : Fin (2 ^ LAYER_HEIGHT))
    (miss : st.trees b = none)
    (unheld : heldTree D pub .top = none ∨ heldTree D pub (.bottom b) = none) :
    signBottomOnce lanes D pub st b = pure (none, st) := by
  rcases hp : heldParam D pub with _ | publicParam <;>
    rcases ht : heldTree D pub .top with _ | top <;>
    rcases hb : heldTree D pub (.bottom b) with _ | gen <;>
    simp_all [signBottomOnce]

private theorem miss_of_cachedTop {st : SignState C} (cached : CachedTop D pub st)
    (b : Fin (2 ^ LAYER_HEIGHT))
    (unheld : heldTree D pub .top = none ∨ heldTree D pub (.bottom b) = none) : st.trees b = none := by
  rcases h : st.trees b with _ | tree
  · rfl
  · have := cached b (by simp [h])
    rcases unheld with u | u <;> simp [u] at this

/-- A request that fails its guard gets no answer from `signAux` and keeps its state, when a kept
tree is a held tree under a held top tree and the parameter is held. -/
private theorem signRequestAnswer_of_not_guard' (st : SignState C) (request : Tsig.Request C)
    (cached : CachedTop D pub st) (param : (heldParam D pub).isSome)
    (guard : ¬ requestGuard D pub request) :
    signRequestAnswer lanes D pub st request = pure (noAnswer request, st) := by
  cases request with
  | corrupt i => rfl
  | tree b =>
    have unheld : heldTree D pub .top = none ∨ heldTree D pub (.bottom b) = none := by
      by_contra hc
      simp only [not_or, ← ne_eq, Option.ne_none_iff_isSome] at hc
      exact guard ⟨param, hc.1, hc.2⟩
    exact signBottomOnce_of_miss lanes D st b (miss_of_cachedTop D cached b unheld) unheld
  | round1 i J leafIndex message =>
    have hp : pub.publicParam i = none := by
      simpa [requestGuard, Option.isSome_iff_ne_none] using guard
    simp [signRequestAnswer, hp, noAnswer]
  | round2 i J leafIndex message parts =>
    simp only [signRequestAnswer]
    split_ifs
    · rfl
    · rcases hp : pub.publicParam i with _ | publicParam
      · rfl
      · have unheld : heldTree D pub .top = none ∨
            heldTree D pub (.bottom (Tsig.treeOf leafIndex)) = none := by
          by_contra hc
          simp only [not_or, ← ne_eq, Option.ne_none_iff_isSome] at hc
          exact guard ⟨by simp [hp], param, hc.1, hc.2⟩
        simp [signBottomOnce_of_miss lanes D st _ (miss_of_cachedTop D cached _ unheld) unheld,
          noAnswer]

/-- A top request that fails its guard gets no answer from `signAux` and keeps its state. -/
private theorem topRequestAnswer_of_not_guard' (st : SignState C) (request : TopRequest C)
    (cached : CachedTop D pub st) (param : (heldParam D pub).isSome)
    (guard : ¬ topGuard D pub request) :
    topRequestAnswer lanes D pub st request = pure (noTopAnswer request, st) := by
  cases request with
  | round1 i J b =>
    simp only [topRequestAnswer]
    split_ifs with hc
    · rfl
    · have hp : (pub.publicParam i).isSome := by
        simpa [Option.isSome_iff_ne_none] using fun h => hc (Or.inr (Or.inr (by simp [h])))
      have unheld : heldTree D pub .top = none ∨ heldTree D pub (.bottom b) = none := by
        by_contra hc'
        simp only [not_or, ← ne_eq, Option.ne_none_iff_isSome] at hc'
        exact guard ⟨hp, param, hc'.1, hc'.2⟩
      simp [signBottomOnce_of_miss lanes D st b (miss_of_cachedTop D cached b unheld) unheld,
        noTopAnswer]
  | round2 i J b parts =>
    simp only [topRequestAnswer]
    split_ifs
    · rfl
    · rcases hp : pub.publicParam i with _ | publicParam
      · simp [noTopAnswer]
      · rcases ht : heldTree D pub .top with _ | topTree
        · simp [noTopAnswer]
        · have unheld : heldTree D pub (.bottom b) = none := by
            simpa [topGuard, hp, param, ht, Option.isSome_iff_ne_none] using guard
          simp [signBottomOnce_of_miss lanes D st b (miss_of_cachedTop D cached b (Or.inr unheld))
            (Or.inr unheld), noTopAnswer]

private theorem support_signRequestAnswer_round1 (st : SignState C) (i : C.Party) (J : C.Quorum)
    (leafIndex : LeafIndex) (message : Message) :
    ∀ x ∈ support (signRequestAnswer lanes D pub st (.round1 i J leafIndex message)),
      x.2.trees = st.trees ∧ x.2.log = st.log := by
  intro x hx
  simp only [signRequestAnswer] at hx
  split_ifs at hx
  · simp only [support_pure, Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨rfl, rfl⟩
  · simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hx
    obtain ⟨_, -, rfl⟩ := hx
    exact ⟨rfl, rfl⟩

end Programs

section Oracles

variable (aes : Aes) (D : Coalition C)

/-- **Signing oracle with the game log**. It uses `signAuxRequests` for signing and top-session
requests and the forgery test of `signAux`. -/
@[reducible] def signHybridAux : AuxOracle (StreamWorld HashSpec C) C where
  Query := SignQuery C
  spec := SignSpec C
  State := SignSide C
  init := (SignState.init, [])
  answer held s x := match x with
    | .request r => ((signAuxRequests aes D held) (.inl r)).run s
    | .top r => ((signAuxRequests aes D held) (.inr r)).run s
    | .test forgery => (fun win => (win, s)) <$>
        simulateQ (keyImpl (hiddenHash (romHash C aes) D).toHash held)
          (signTest (hiddenHash (romHash C aes) D).toHash.lanes D held.public s.1 forgery)

/-- **Guarded dealer oracle**. It uses `dealerRequests` for signing and top-session requests
and `dealerTest` when a top tree is held. -/
@[reducible] def dealerHybridAux (top : GenTree) (init : DealerSide C) :
    AuxOracle (StreamWorld HashSpec C) C where
  Query := SignQuery C
  spec := SignSpec C
  State := DealerSide C
  init := init
  answer held s x := match x with
    | .request r => ((dealerRequests aes D held.public top) (.inl r)).run s
    | .top r => ((dealerRequests aes D held.public top) (.inr r)).run s
    | .test forgery => match heldTree D held.public .top with
      | some _ => (fun win => (win, s)) <$> dealerTest aes D top s.1 s.2 forgery
      | none => pure (false, s)

/-- **The held keys of the dealer**. Each honest operator holds the keys of the dealer, the
corrupt operators of the dealer are the coalition, and the held parameter and the held
seeds are the values of the dealer. The top tree `top` is the top tree of the dealer. -/
structure DealerKeys (keys : C.Party → Option (Tsig.Keys C)) (stD : Tsig.SignerState C)
    (top : GenTree) : Prop where
  honest : ∀ i, i ∉ D.1 → keys i = some (stD.dealer.keys i)
  corrupt : stD.corrupt = D.1
  seeds : gameSeeds D keys = stD.dealer.seeds
  gameParam : gameParam D keys = stD.dealer.publicParam
  param : ∀ kept, heldParam D (Held.public ⟨keys, kept⟩) = some stD.dealer.publicParam
  toTop : top.toTop = stD.dealer.top

/-- **Invariant for the ideal continuation**. The held keys agree, the held trees and opened
values are settled, and cached trees have matching held trees. The logs agree on released
operators and each honest second-round answer has its held bottom tree. -/
def MainGood {σ : Type} (keys : C.Party → Option (Tsig.Keys C)) (stD : Tsig.SignerState C)
    (top : GenTree) (s : CeremonyState C σ (SignSide C)) (w : World HashSpec C) : Prop :=
  s.held.keys = keys ∧
  Settled w (dealerTree (hiddenHash (romHash C aes) D).toHash stD.dealer.publicParam
    stD.dealer.seeds .top) top ∧
  (∀ gen, heldTree D s.held.public .top = some gen → gen = top) ∧
  (∀ b gen, heldTree D s.held.public (.bottom b) = some gen →
    Settled w (dealerTree (hiddenHash (romHash C aes) D).toHash stD.dealer.publicParam
      stD.dealer.seeds (.bottom b)) gen) ∧
  KeptSettled (hiddenHash (romHash C aes) D).toHash stD.dealer.seeds w s.aux.1 ∧
  CachedTop D s.held.public s.aux.1 ∧
  LogRelated D s.aux.1 s.aux.2 ∧
  ∀ leafIndex message i, i ∈ Tsig.signersAt s.aux.2 leafIndex message → i ∉ D.1 →
    (heldTree D s.held.public (.bottom (Tsig.treeOf leafIndex))).isSome

end Oracles

section Step

variable {aes : Aes} {D : Coalition C} {keys : C.Party → Option (Tsig.Keys C)} {stD : Tsig.SignerState C} {top : GenTree}

/-- Equal laws in each context are closed under a map of the results. -/
theorem LawEq.map_left {good : World HashSpec C → Prop} {α β : Type}
    {oa ob : OracleComp (unifSpec + StreamWorld HashSpec C) α} (h : LawEq good oa ob) (g : α → β) :
    LawEq good (g <$> oa) (g <$> ob) := by
  simpa only [map_eq_bind_pure_comp] using h.bind_left (pure ∘ g)

private theorem heldDealer_of_main {held : Held C} (dk : DealerKeys D keys stD top)
    (hkeys : held.keys = keys) (htop : heldTree D held.public .top = some top) :
    HeldDealer D held stD top := by
  obtain ⟨heldKeys, kept⟩ := held
  subst hkeys
  exact ⟨dk.honest, dk.corrupt, dk.seeds, dk.param kept, htop, dk.toTop⟩

private theorem heldParam_of_main {held : Held C} (dk : DealerKeys D keys stD top)
    (hkeys : held.keys = keys) : (heldParam D held.public).isSome := by
  obtain ⟨heldKeys, kept⟩ := held
  subst hkeys
  simp [dk.param kept]

/-- Without a held top tree the handlers agree in law. Both use the dealer's first-round answer
and refuse the other requests. -/
private theorem requestNoTop_lawEq {σ : Type} (dk : DealerKeys D keys stD top)
    (s : CeremonyState C σ (SignSide C)) (hkeys : s.held.keys = keys)
    (ht : heldTree D s.held.public .top = none) (t : (RequestSpec C).Domain) :
    LawEq (MainGood aes D keys stD top s)
      ((fun p => (p.1, hybridStateOf stD p.2)) <$> ((signAuxRequests aes D s.held) t).run s.aux)
      (((dealerRequests aes D s.held.public top) t).run (hybridStateOf stD s.aux)) := by
  set H := (hiddenHash (romHash C aes) D).toHash
  have param := heldParam_of_main dk hkeys
  have noTop : ¬ (heldTree D s.held.public .top).isSome := by simp [ht]
  have pureFact : ∀ {α : Type} {x y : OracleComp (unifSpec + StreamWorld HashSpec C) α},
      (CachedTop D s.held.public s.aux.1 → LawEq (MainGood aes D keys stD top s) x y) →
        LawEq (MainGood aes D keys stD top s) x y :=
    fun hxy => LawEq.of_fact (fun _ hw => hw.2.2.2.2.2.1) hxy
  rcases t with request | request
  · rw [signAuxRequests_inl]
    simp only [dealerRequests, StateT.run_mk, hybridStateOf, Functor.map_map]
    by_cases guard : requestGuard D s.held.public request
    · simp only [gameLogAfter, guard, ite_true]
      cases request with
      | corrupt i => exact absurd guard id
      | tree b => exact absurd guard.2.1 noTop
      | round2 i J leafIndex message parts => exact absurd guard.2.2.1 noTop
      | round1 i J leafIndex message =>
        have answer : LawEq (MainGood aes D keys stD top s)
            ((fun x => (x.1, dealerStateOf stD x.2)) <$>
              simulateQ (keyImpl H s.held)
                (signRequestAnswer H.lanes D s.held.public s.aux.1 (.round1 i J leafIndex message)))
            (Tsig.answer H (dealerStateOf stD s.aux.1) (.round1 i J leafIndex message)) :=
          LawEq.of_eq (signRequestAnswer_round1_eq_answer _ s.held D stD (hkeys ▸ dk.honest)
            dk.corrupt s.aux.1 i J leafIndex message)
        have h₂ := LawEq.bind_left answer fun x =>
          (pure (x.1, x.2, s.aux.2 ++ [⟨.round1 i J leafIndex message, x.1⟩]) :
            OracleComp (unifSpec + StreamWorld HashSpec C)
              (Tsig.OperatorSpec C (.round1 i J leafIndex message) × DealerSide C))
        simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind] at h₂ ⊢
        exact h₂
    · simp only [guard, ite_false]
      refine pureFact fun cached => LawEq.of_eq ?_
      rw [signRequestAnswer_of_not_guard' H.lanes D s.aux.1 request cached param guard]
      simp [gameLogAfter, guard, dealerStateOf]
  · rw [signAuxRequests_inr]
    simp only [dealerRequests, StateT.run_mk, hybridStateOf, Functor.map_map]
    have guard : ¬ topGuard D s.held.public request := by
      cases request <;> exact fun g => noTop g.2.2.1
    simp only [guard, ite_false]
    refine pureFact fun cached => LawEq.of_eq ?_
    rw [topRequestAnswer_of_not_guard' H.lanes D s.aux.1 request cached param guard]
    simp

private theorem hybridGood_of_main {σ : Type} {s : CeremonyState C σ (SignSide C)}
    {w : World HashSpec C} (hw : MainGood aes D keys stD top s w) :
    HybridGood aes D s.held stD top s.aux w :=
  ⟨hw.2.1, hw.2.2.2.1, hw.2.2.2.2.1, fun b hb => (hw.2.2.2.2.2.1 b hb).2, hw.2.2.2.2.2.2.1,
    hw.2.2.2.2.2.2.2⟩

/-- On the held keys of the dealer, each query to the oracle `Aux` of `signAux` (with its state
mapped by `hybridStateOf`) and to the oracle `Aux` of the guarded dealer have one law in
each context, from each state and world with `MainGood`. -/
private theorem auxStep_lawEq {σ : Type} (dk : DealerKeys D keys stD top) (init : DealerSide C)
    (s : CeremonyState C σ (SignSide C)) (x : SignQuery C) :
    LawEq (MainGood aes D keys stD top s)
      ((fun r => (r.1, hybridStateOf stD r.2)) <$> (signHybridAux aes D).answer s.held s.aux x)
      ((dealerHybridAux aes D top init).answer s.held (hybridStateOf stD s.aux) x) := by
  refine LawEq.of_fact (fun _ hw => hw.1) fun hkeys => ?_
  rcases ht : heldTree D s.held.public .top with _ | gen
  · cases x with
    | request r => exact requestNoTop_lawEq dk s hkeys ht (.inl r)
    | top r => exact requestNoTop_lawEq dk s hkeys ht (.inr r)
    | test forgery =>
      simp only [signHybridAux, dealerHybridAux, ht, signTest_of_heldTree_top _ D _ _ forgery ht]
      exact LawEq.refl _ _
  · refine LawEq.of_fact (fun _ hw => hw.2.2.1 gen ht) fun hg => ?_
    subst hg
    have h := heldDealer_of_main dk hkeys ht
    cases x with
    | request r => exact lawEq_of_imp (hybridStep_lawEq h (.inl r) s.aux) (fun _ hw => hybridGood_of_main hw)
    | top r => exact lawEq_of_imp (hybridStep_lawEq h (.inr r) s.aux) (fun _ hw => hybridGood_of_main hw)
    | test forgery =>
      simp only [signHybridAux, dealerHybridAux, ht, Functor.map_map]
      exact lawEq_of_imp (LawEq.map_left (signTest_lawEq_dealerTest (aes := aes) h s.aux forgery)
        fun win => (win, hybridStateOf stD s.aux)) (fun _ hw => hybridGood_of_main hw)

private theorem MainGood.mono {σ : Type} {s : CeremonyState C σ (SignSide C)} {w w' : World HashSpec C}
    (h : MainGood aes D keys stD top s w) (le : w ≤ w') : MainGood aes D keys stD top s w' :=
  ⟨h.1, h.2.1.mono le, h.2.2.1, fun b gen hb => (h.2.2.2.1 b gen hb).mono le,
    fun b t ρ hb => (h.2.2.2.2.1 b t ρ hb).mono le, h.2.2.2.2.2⟩

private theorem main_of_hybridGood {σ : Type} {s : CeremonyState C σ (SignSide C)} {aux : SignSide C}
    {w w' : World HashSpec C} (hw : MainGood aes D keys stD top s w)
    (htop : heldTree D s.held.public .top = some top) (h : HybridGood aes D s.held stD top aux w') :
    MainGood aes D keys stD top { s with aux := aux } w' :=
  ⟨hw.1, h.1, hw.2.2.1, h.2.1, h.2.2.1, fun b hb => ⟨by simp [htop], h.2.2.2.1 b hb⟩, h.2.2.2.2.1,
    h.2.2.2.2.2⟩

private theorem mem_support_run_map' {α β : Type} (φ : α → β)
    (oa : OracleComp (unifSpec + StreamWorld HashSpec C) α) (w : World HashSpec C)
    (p : β × World HashSpec C) (hp : p ∈ support ((simulateQ worldImpl (φ <$> oa)).run w)) :
    ∃ q ∈ support ((simulateQ worldImpl oa).run w), p = (φ q.1, q.2) := by
  rw [simulateQ_map, StateT.run_map, support_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  exact ⟨q, hq, rfl⟩

private theorem mem_support_of_run'' {α : Type} {oa : OracleComp (unifSpec + StreamWorld HashSpec C) α}
    {w : World HashSpec C} {q : α × World HashSpec C}
    (hq : q ∈ support ((simulateQ worldImpl oa).run w)) : q.1 ∈ support oa :=
  support_simulateQ_run'_subset worldImpl oa w (by rw [StateT.run'_eq, support_map]; exact ⟨q, hq, rfl⟩)

/-- With no held top tree, a request to `signAux` keeps `MainGood`. -/
private theorem requestNoTop_keep {σ : Type} (dk : DealerKeys D keys stD top)
    (s : CeremonyState C σ (SignSide C)) (w : World HashSpec C) (hw : MainGood aes D keys stD top s w)
    (ht : heldTree D s.held.public .top = none) (t : (RequestSpec C).Domain)
    (p : (((RequestSpec C).Range t) × SignSide C) × World HashSpec C)
    (hp : p ∈ support ((simulateQ worldImpl (((signAuxRequests aes D s.held) t).run s.aux)).run w)) :
    MainGood aes D keys stD top { s with aux := p.1.2 } p.2 := by
  set H := (hiddenHash (romHash C aes) D).toHash
  have param := heldParam_of_main dk hw.1
  have noTop : ¬ (heldTree D s.held.public .top).isSome := by simp [ht]
  obtain ⟨hk, hTop, hheldTop, hBottom, hKept, hCached, hLog, hSigners⟩ := hw
  rcases t with request | request
  · by_cases guard : requestGuard D s.held.public request
    · cases request with
      | corrupt i => exact absurd guard id
      | tree b => exact absurd guard.2.1 noTop
      | round2 i J leafIndex message parts => exact absurd guard.2.2.1 noTop
      | round1 i J leafIndex message =>
        rw [signAuxRequests_inl] at hp
        obtain ⟨q, hq, rfl⟩ := mem_support_run_map' _ _ _ _ hp
        have le := run_support_le _ w q hq
        have hsupp : q.1 ∈ support (signRequestAnswer H.lanes D s.held.public s.aux.1
            (.round1 i J leafIndex message)) :=
          support_simulateQ_subset (keyImpl H s.held) _ (mem_support_of_run'' hq)
        obtain ⟨htrees, hlog⟩ := support_signRequestAnswer_round1 H.lanes D s.aux.1 i J leafIndex
          message q.1 hsupp
        refine ⟨hk, hTop.mono le, hheldTop, fun b gen hb => (hBottom b gen hb).mono le,
          fun b t ρ hb => (hKept b t ρ (by simpa only [htrees] using hb)).mono le,
          fun b hb => hCached b (by simpa only [htrees] using hb), ?_, ?_⟩
        · simp only [gameLogAfter, guard, ite_true, hlog]
          exact logRelated_append D s.aux.1 q.1.2 s.aux.2 _ hLog
        · intro leafIndex' message' j hj hjD
          simp only [gameLogAfter, guard, ite_true, Tsig.signersAt, List.filterMap_append,
            List.toFinset_append, Finset.mem_union] at hj
          rcases hj with hj | hj
          · exact hSigners _ _ j hj hjD
          · simp [Tsig.signerOf] at hj
    · rw [signAuxRequests_inl, signRequestAnswer_of_not_guard' H.lanes D s.aux.1 request hCached
        param guard] at hp
      simp only [simulateQ_pure, map_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hp
      subst hp
      refine ⟨hk, hTop, hheldTop, hBottom, hKept, hCached, ?_, ?_⟩
      · simp only [gameLogAfter, guard, ite_false]
        intro leafIndex message
        simp only [releasedAt, signersAt_append_noAnswer]
        exact hLog leafIndex message
      · simpa only [gameLogAfter, guard, ite_false] using hSigners
  · have guard : ¬ topGuard D s.held.public request := by
      cases request <;> exact fun g => noTop g.2.2.1
    rw [signAuxRequests_inr, topRequestAnswer_of_not_guard' H.lanes D s.aux.1 request hCached
      param guard] at hp
    simp only [simulateQ_pure, map_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hp
    subst hp
    exact ⟨hk, hTop, hheldTop, hBottom, hKept, hCached, hLog, hSigners⟩

/-- On the held keys of the dealer, each query to the oracle `Aux` of `signAux` keeps
`MainGood`. -/
private theorem auxKeep {σ : Type} (dk : DealerKeys D keys stD top) (s : CeremonyState C σ (SignSide C))
    (x : SignQuery C) (w : World HashSpec C) (hw : MainGood aes D keys stD top s w)
    (p : ((SignSpec C x) × SignSide C) × World HashSpec C)
    (hp : p ∈ support ((simulateQ worldImpl ((signHybridAux aes D).answer s.held s.aux x)).run w)) :
    MainGood aes D keys stD top { s with aux := p.1.2 } p.2 := by
  rcases ht : heldTree D s.held.public .top with _ | gen
  · cases x with
    | request r => exact requestNoTop_keep dk s w hw ht (.inl r) p hp
    | top r => exact requestNoTop_keep dk s w hw ht (.inr r) p hp
    | test forgery =>
      simp only [signHybridAux, signTest_of_heldTree_top _ D _ _ forgery ht] at hp
      subst hp
      exact hw
  · obtain rfl := hw.2.2.1 gen ht
    have h := heldDealer_of_main dk hw.1 ht
    cases x with
    | request r => exact main_of_hybridGood hw ht (hybridKeep h (.inl r) s.aux w (hybridGood_of_main hw) p hp)
    | top r => exact main_of_hybridGood hw ht (hybridKeep h (.inr r) s.aux w (hybridGood_of_main hw) p hp)
    | test forgery =>
      simp only [signHybridAux] at hp
      obtain ⟨q, hq, rfl⟩ := mem_support_run_map' _ _ _ _ hp
      exact hw.mono (run_support_le _ w q hq)

end Step

section Delivered

variable {aes : Aes} {D : Coalition C} {keys : C.Party → Option (Tsig.Keys C)}
  {stD : Tsig.SignerState C} {top : GenTree} (circuits : RowCircuits) (settings : Settings)
  (ceremonies : ℕ)
  (program : ℕ → Tree → OracleComp (unifSpec + StreamWorld HashSpec C)
    (C.Party → PartyM (StreamWorld HashSpec C) C E RealSpec GenTree))
  (monitor : (C.Party → Option (Tsig.Keys C)) → Tree → (C.Party → Option GenTree) →
    OracleComp (unifSpec + StreamWorld HashSpec C) Bool)
  (net : NetAdversary (StreamWorld HashSpec C) C E)
  (main : OracleComp ((unifSpec + StreamWorld HashSpec C) +
    ((CeremonySpec C + SignSpec C) + StateSpec net.State)) Bool)

/-- An auxiliary request uses the held keys and updates only the auxiliary state. -/
theorem auxRequest_run {σ : Type} (X : AuxOracle (StreamWorld HashSpec C) C) (x : X.Query)
    (s : CeremonyState C σ X.State) :
    (auxRequest publicRoles X x).run s =
      (fun r => (r.1, { s with aux := r.2 })) <$> X.answer s.held s.aux x := by
  simp only [auxRequest, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift, publicRoles,
    bind_assoc, map_eq_bind_pure_comp]
  refine bind_congr fun r => ?_
  rcases r with ⟨a, aux⟩
  simp

section Equations

variable {X : AuxOracle (StreamWorld HashSpec C) C} (A : CeremonyAdversary (StreamWorld HashSpec C) C E X)

/-- The handler lifts a base query directly into the stream world. -/
theorem deliveredImpl_coin (t : (unifSpec + StreamWorld HashSpec C).Domain) :
    deliveredImpl publicRoles (hiddenHash (romHash C aes) D) circuits settings D ceremonies program
      monitor A (.inl t) = StateT.lift (liftM ((unifSpec + StreamWorld HashSpec C).query t)) := rfl

/-- The handler sends an auxiliary query to the auxiliary oracle. -/
theorem deliveredImpl_auxQuery (x : X.Query) :
    deliveredImpl publicRoles (hiddenHash (romHash C aes) D) circuits settings D ceremonies program
      monitor A (.inr (.inl (.inr x))) = auxRequest publicRoles X x := rfl

/-- A state read returns the network adversary's state. -/
theorem deliveredImpl_read :
    deliveredImpl publicRoles (hiddenHash (romHash C aes) D) circuits settings D ceremonies program
      monitor A (.inr (.inr .read)) = (·.adversary) <$> get := rfl

/-- A state write updates only the network adversary's state. -/
theorem deliveredImpl_write (state : A.net.State) :
    deliveredImpl publicRoles (hiddenHash (romHash C aes) D) circuits settings D ceremonies program
      monitor A (.inr (.inr (.write state))) = modify fun s => { s with adversary := state } := rfl

end Equations

/-- Each query of `main` to the oracles of the ideal process with `signAux` (with the state of
`Aux` mapped by `hybridStateOf`) and with the guarded dealer have one law in each context,
from each state and world with `MainGood`. -/
private theorem deliveredStep_lawEq (dk : DealerKeys D keys stD top) (init : DealerSide C)
    (t : ((unifSpec + StreamWorld HashSpec C) +
      ((CeremonySpec C + SignSpec C) + StateSpec net.State)).Domain)
    (s : CeremonyState C net.State (SignSide C)) :
    LawEq (MainGood aes D keys stD top s)
      ((fun p => (p.1, mapAux (hybridStateOf stD) p.2)) <$>
        ((deliveredImpl publicRoles (hiddenHash (romHash C aes) D) circuits settings D ceremonies
          program monitor
          (⟨net, main⟩ : CeremonyAdversary (StreamWorld HashSpec C) C E (signHybridAux aes D))) t).run s)
      (((deliveredImpl publicRoles (hiddenHash (romHash C aes) D) circuits settings D ceremonies
          program monitor
          (⟨net, main⟩ : CeremonyAdversary (StreamWorld HashSpec C) C E
            (dealerHybridAux aes D top init))) t).run (mapAux (hybridStateOf stD) s)) := by
  rcases t with t | (tree | x) | (_ | state)
  · rw [deliveredImpl_coin, deliveredImpl_coin]
    exact LawEq.of_eq (by simp [mapAux])
  · exact LawEq.of_eq (deliveredRequest_mapAux publicRoles _ circuits settings D ceremonies program
      monitor _ net tree s)
  · rw [deliveredImpl_auxQuery, deliveredImpl_auxQuery, auxRequest_run, auxRequest_run,
      Functor.map_map]
    have h := LawEq.map_left (auxStep_lawEq (aes := aes) dk init s x)
      fun r => (r.1, { mapAux (hybridStateOf stD) s with aux := r.2 })
    simp only [Functor.map_map] at h
    exact h
  · rw [deliveredImpl_read, deliveredImpl_read]
    exact LawEq.of_eq rfl
  · rw [deliveredImpl_write, deliveredImpl_write]
    exact LawEq.of_eq rfl

/-- On the held keys of the dealer, each query of `main` keeps `MainGood`. -/
private theorem deliveredKeep (dk : DealerKeys D keys stD top)
    (t : ((unifSpec + StreamWorld HashSpec C) +
      ((CeremonySpec C + SignSpec C) + StateSpec net.State)).Domain)
    (s : CeremonyState C net.State (SignSide C)) (w : World HashSpec C)
    (hw : MainGood aes D keys stD top s w)
    (p : (_ × CeremonyState C net.State (SignSide C)) × World HashSpec C)
    (hp : p ∈ support ((simulateQ worldImpl (((deliveredImpl publicRoles (hiddenHash (romHash C aes) D)
      circuits settings D ceremonies program monitor
      (⟨net, main⟩ : CeremonyAdversary (StreamWorld HashSpec C) C E (signHybridAux aes D))) t).run
        s)).run w)) :
    MainGood aes D keys stD top p.1.2 p.2 := by
  have le := run_support_le _ w p hp
  rcases t with t | (tree | x) | (_ | state)
  · rw [deliveredImpl_coin] at hp
    have hs := mem_support_of_run'' hp
    simp only [StateT.run_lift, support_bind,
      support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hs
    obtain ⟨_, -, hs⟩ := hs
    rw [hs]
    exact hw.mono le
  · obtain ⟨-, hkeys, haux, keep, new⟩ := deliveredRequest_keep aes D circuits settings ceremonies
      program monitor net tree s w p hp
    obtain ⟨hk, hTop, hheldTop, hBottom, hKept, hCached, hLog, hSigners⟩ := hw
    have hparam : gameParam D s.held.keys = stD.dealer.publicParam := hk ▸ dk.gameParam
    have hseeds : gameSeeds D s.held.keys = stD.dealer.seeds := hk ▸ dk.seeds
    rw [hparam, hseeds] at new
    refine ⟨hkeys.trans hk, hTop.mono le, fun gen hg => ?_, fun b gen hg => ?_,
      fun b t ρ hb => (hKept b t ρ (haux ▸ hb)).mono le, fun b hb => ?_, haux ▸ hLog,
      fun leafIndex message i hi hiD => ?_⟩
    · rcases new .top gen hg with hold | ⟨rfl, hnew⟩
      · exact hheldTop gen hold
      · exact Settled.unique hnew (hTop.mono le)
    · rcases new (.bottom b) gen hg with hold | ⟨rfl, hnew⟩
      · exact (hBottom b gen hold).mono le
      · exact hnew
    · obtain ⟨htop, hbot⟩ := hCached b (haux ▸ hb)
      obtain ⟨g₁, hg₁⟩ := Option.isSome_iff_exists.1 htop
      obtain ⟨g₂, hg₂⟩ := Option.isSome_iff_exists.1 hbot
      exact ⟨by simp [keep _ _ hg₁], by simp [keep _ _ hg₂]⟩
    · obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 (hSigners leafIndex message i (haux ▸ hi) hiD)
      simp [keep _ _ hg]
  · rw [deliveredImpl_auxQuery, auxRequest_run] at hp
    obtain ⟨q, hq, rfl⟩ := mem_support_run_map' _ _ _ _ hp
    exact auxKeep dk s x w hw q hq
  · rw [deliveredImpl_read] at hp
    simp at hp
    subst hp
    exact hw
  · rw [deliveredImpl_write] at hp
    simp at hp
    subst hp
    exact hw

/-- On the held keys of the dealer, each program of `main` has one law on the oracles of the
ideal process with `signAux` (with the state of `Aux` mapped by `hybridStateOf`) and with
the guarded dealer, from each state and world with `MainGood`. -/
theorem idealMain_lawEq (dk : DealerKeys D keys stD top) (init : DealerSide C) {α : Type}
    (oa : OracleComp ((unifSpec + StreamWorld HashSpec C) +
      ((CeremonySpec C + SignSpec C) + StateSpec net.State)) α)
    (s : CeremonyState C net.State (SignSide C)) :
    LawEq (MainGood aes D keys stD top s)
      ((fun p => (p.1, mapAux (hybridStateOf stD) p.2)) <$>
        (simulateQ (deliveredImpl publicRoles (hiddenHash (romHash C aes) D) circuits settings D
          ceremonies program monitor
          (⟨net, main⟩ : CeremonyAdversary (StreamWorld HashSpec C) C E (signHybridAux aes D))) oa).run s)
      ((simulateQ (deliveredImpl publicRoles (hiddenHash (romHash C aes) D) circuits settings D
          ceremonies program monitor
          (⟨net, main⟩ : CeremonyAdversary (StreamWorld HashSpec C) C E
            (dealerHybridAux aes D top init))) oa).run (mapAux (hybridStateOf stD) s)) :=
  simulateQ_lawEq_map _ _ _ _
    (deliveredStep_lawEq circuits settings ceremonies program monitor net main dk init)
    (deliveredKeep circuits settings ceremonies program monitor net main dk) oa s

end Delivered

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing
