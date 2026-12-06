module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Simulation.HybridRelabel

/-!
# Game 4 on the placeholders and the hash calls of the forger

`callRunWith` keeps the list of the hash calls of the forger in the place of the hit flag of
`hitRunWith` (`hitRunWith_eq_map_callRunWith`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

variable {C : Committee}

/-- The monad of a game with the list of the hash calls of the forger and the binding flag. -/
abbrev CallM (C : Committee) := StateT (List (unifSpec + HashSpec).Domain × Bool) (GameM HashSpec C)

variable (hash : Tsig.Hash C (OracleComp (unifSpec + HashSpec))) (D : Coalition C)

/-- The run of the forger of `hitRunWith`, with the list of the hash calls of the forger in the place
of the hit flag. -/
def callRunWith {α : Type}
    (makeTop : Tsig.Dealer C → OracleComp (unifSpec + HashSpec) (GenTree × α))
    (answer : α → GenTree → Tsig.SignerState C → (request : TopRequest C) →
      OracleComp (unifSpec + HashSpec) ((TopSessionSpec C request × Bool) × Tsig.SignerState C))
    (B : TopForger HashSpec C) (out : Tsig.PublicOutput) (st : Tsig.SignerState C) :
    OracleComp (unifSpec + HashSpec) (List (unifSpec + HashSpec).Domain) := do
  let (top, values) ← makeTop st.dealer
  let forgerCalls : QueryImpl (unifSpec + HashSpec) (CallM C) := fun t =>
    StateT.mk fun flags => (·, (t :: flags.1, flags.2)) <$>
      QueryImpl.ofLift (unifSpec + HashSpec) (GameM HashSpec C) t
  let operators : QueryImpl (Tsig.OperatorSpec C) (CallM C) := fun request =>
    StateT.lift (staticOperators hash request)
  let topOperators : QueryImpl (TopSessionSpec C) (CallM C) := fun request =>
    StateT.mk fun flags => StateT.mk fun st => do
      let ((value, bad), st) ← liftM (answer values top st request)
      pure ((value, (flags.1, flags.2 || bad)), st)
  let run : CallM C Tsig.Forgery := do
    let coalition ← StateT.lift (corruptCoalition hash D)
    simulateQ (forgerCalls + (operators + topOperators)) (B.main ⟨out.publicKey, top, coalition⟩)
  let (((forgery, calls, _), _), log) ← ((run.run ([], false)).run st).run
  let _ ← Tsig.checkForgery (Tsig.scheme C hash) out st (forgery, log)
  pure calls

/-- The hit flag of the run of the forger is the event that one of its hash calls is at a hidden
input. -/
private theorem hitRunWith_eq_map_callRunWith {α : Type}
    (makeTop : Tsig.Dealer C → OracleComp (unifSpec + HashSpec) (GenTree × α))
    (answer : α → GenTree → Tsig.SignerState C → (request : TopRequest C) →
      OracleComp (unifSpec + HashSpec) ((TopSessionSpec C request × Bool) × Tsig.SignerState C))
    (B : TopForger HashSpec C) (out : Tsig.PublicOutput) (st : Tsig.SignerState C) :
    hitRunWith hash D makeTop answer B out st =
      (fun calls => decide (∃ t ∈ calls, IsHiddenCall D st.dealer t)) <$>
        callRunWith hash D makeTop answer B out st := by
  unfold hitRunWith callRunWith
  simp only [map_bind]
  refine bind_congr fun topValues => ?_
  obtain ⟨top, values⟩ := topValues
  dsimp only
  let flagCalls : QueryImpl (unifSpec + HashSpec) (FlagM C) := fun t =>
    StateT.mk fun flags => (·, (flags.1 || decide (IsHiddenCall D st.dealer t), flags.2)) <$>
      QueryImpl.ofLift (unifSpec + HashSpec) (GameM HashSpec C) t
  let listCalls : QueryImpl (unifSpec + HashSpec) (CallM C) := fun t =>
    StateT.mk fun flags => (·, (t :: flags.1, flags.2)) <$>
      QueryImpl.ofLift (unifSpec + HashSpec) (GameM HashSpec C) t
  let flagOperators : QueryImpl (Tsig.OperatorSpec C) (FlagM C) := fun request =>
    StateT.lift (staticOperators hash request)
  let listOperators : QueryImpl (Tsig.OperatorSpec C) (CallM C) := fun request =>
    StateT.lift (staticOperators hash request)
  let flagTop : QueryImpl (TopSessionSpec C) (FlagM C) := fun request =>
    StateT.mk fun flags => StateT.mk fun st => do
      let ((value, bad), st) ← liftM (answer values top st request)
      pure ((value, (flags.1, flags.2 || bad)), st)
  let listTop : QueryImpl (TopSessionSpec C) (CallM C) := fun request =>
    StateT.mk fun flags => StateT.mk fun st => do
      let ((value, bad), st) ← liftM (answer values top st request)
      pure ((value, (flags.1, flags.2 || bad)), st)
  let flagImpl := flagCalls + (flagOperators + flagTop)
  let listImpl := listCalls + (listOperators + listTop)
  let f : List (unifSpec + HashSpec).Domain × Bool → Bool × Bool := fun s =>
    (decide (∃ t ∈ s.1, IsHiddenCall D st.dealer t), s.2)
  have hstep : ∀ t s, (flagImpl t).run (f s) = Prod.map id f <$> (listImpl t).run s := by
    rintro (t | (request | request)) s
    · simp only [flagImpl, listImpl, flagCalls, listCalls, f, QueryImpl.add_apply_inl,
        StateT.run_mk, Functor.map_map]
      congr 1
      funext a
      simp only [Prod.map, id, List.mem_cons, exists_eq_or_imp, Prod.mk.injEq, and_true]
      by_cases h : IsHiddenCall D st.dealer t <;> simp [h]
    · simp [flagImpl, listImpl, flagOperators, listOperators, f]
    · simp only [flagImpl, listImpl, flagTop, listTop, f, QueryImpl.add_apply_inr]
      refine StateT.ext fun st' => ?_
      simp only [StateT.run_map, StateT.run_mk, map_bind, map_pure]
      rfl
  have hrun : ∀ s, (do
        let coalition ← StateT.lift (corruptCoalition hash D)
        simulateQ flagImpl (B.main ⟨out.publicKey, top, coalition⟩) : FlagM C Tsig.Forgery).run (f s) =
      Prod.map id f <$> (do
        let coalition ← StateT.lift (corruptCoalition hash D)
        simulateQ listImpl (B.main ⟨out.publicKey, top, coalition⟩) : CallM C Tsig.Forgery).run s := by
    intro s
    simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, map_bind]
    exact bind_congr fun c => run_simulateQ_map_state listImpl flagImpl f hstep _ s
  have h0 := hrun ([], false)
  have hf0 : f ([], false) = (false, false) := by simp [f]
  rw [hf0] at h0
  simp only [flagImpl, flagCalls, flagOperators, flagTop, listImpl, listCalls, listOperators,
    listTop] at h0
  rw [h0]
  simp only [StateT.run_map, WriterT.run_map', bind_map_left, map_pure]
  refine bind_congr fun a => bind_congr fun _ => ?_
  rfl

private theorem thresholdPrf_relabelTsig (σ : Seed → Seed) (seeds : C.Term → Seed) :
    Tsig.thresholdPrf (relabelTsig σ hash) seeds = Tsig.thresholdPrf hash fun T => σ (seeds T) := by
  funext publicParam input suffix
  cases input <;> rfl

private theorem honestSignature_relabelDealer (σ : Seed → Seed) (dealer : Tsig.Dealer C) :
    Tsig.honestSignature hash (relabelDealer σ dealer) =
      Tsig.honestSignature (relabelTsig σ hash) dealer := by
  funext leafIndex message
  unfold Tsig.honestSignature
  rw [bottomTree_relabelTsig, thresholdPrf_relabelTsig]
  rfl

/-- The forgery test on the state with the dealer after `σ` is the test with the hash calls after
`σ`. -/
theorem checkForgery_relabelSigner (σ : Seed → Seed) (out : Tsig.PublicOutput)
    (st : Tsig.SignerState C) (y : Tsig.Forgery × QueryLog (Tsig.OperatorSpec C)) :
    Tsig.checkForgery (Tsig.scheme C hash) out (relabelSigner σ st) y =
      Tsig.checkForgery (Tsig.scheme C (relabelTsig σ hash)) out st y := by
  simp only [Tsig.checkForgery, Tsig.scheme]
  rw [show (relabelSigner σ st).dealer = relabelDealer σ st.dealer from rfl,
    honestSignature_relabelDealer]
  rfl

/-- Two simulations into a state over a state whose steps agree after a map of the inner state
agree after the map. -/
theorem run_simulateQ_map_inner {ι : Type} {spec : OracleSpec ι} {M : Type → Type} [Monad M]
    [LawfulMonad M] {F S : Type} (impl₁ impl₂ : QueryImpl spec (StateT F (StateT S M))) (g : S → S)
    (h : ∀ t fl s, ((impl₂ t).run fl).run (g s) = Prod.map id g <$> ((impl₁ t).run fl).run s)
    {α : Type} (oa : OracleComp spec α) (fl : F) (s : S) :
    ((simulateQ impl₂ oa).run fl).run (g s) = Prod.map id g <$> ((simulateQ impl₁ oa).run fl).run s := by
  induction oa using OracleComp.inductionOn generalizing fl s with
  | pure x => simp
  | query_bind t oa ih =>
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, StateT.run_bind, map_bind]
      rw [h t fl s, bind_map_left]
      exact bind_congr fun x => ih x.1.1 x.1.2 x.2

private theorem corruptStep_relabelTsig (σ : Seed → Seed) :
    corruptStep (relabelTsig σ hash) D = corruptStep hash D := by
  funext i
  refine StateT.ext fun s => WriterT.ext _ _ ?_
  by_cases hi : i ∈ D.1
  · rw [run_corruptStep_of_mem _ D hi, run_corruptStep_of_mem _ D hi]
  · rw [run_corruptStep_of_not_mem _ D hi, run_corruptStep_of_not_mem _ D hi]

/-- Reading coalition keys uses no hash, so relabelling the hash leaves that computation
unchanged. -/
theorem corruptCoalition_relabelTsig (σ : Seed → Seed) :
    corruptCoalition (relabelTsig σ hash) D = corruptCoalition hash D := by
  rw [corruptCoalition_eq_mapM, corruptCoalition_eq_mapM, corruptStep_relabelTsig]

/-- The run of the forger on the state with the dealer after `σ` is the run with the hash calls
after `σ`, when `σ` fixes `zeroSeed` and the keys of the coalition, and the top tree and the
operators of the top sessions read the dealer the same way. -/
private theorem callRunWith_relabelSigner (σ : Seed → Seed) (hzero : σ zeroSeed = zeroSeed) {α : Type}
    (makeTop makeTop' : Tsig.Dealer C → OracleComp (unifSpec + HashSpec) (GenTree × α))
    (answer answer' : α → GenTree → Tsig.SignerState C → (request : TopRequest C) →
      OracleComp (unifSpec + HashSpec) ((TopSessionSpec C request × Bool) × Tsig.SignerState C))
    (hmake : ∀ dealer, makeTop (relabelDealer σ dealer) = makeTop' dealer)
    (hanswer : ∀ values top st request, answer values top (relabelSigner σ st) request =
      Prod.map id (relabelSigner σ) <$> answer' values top st request)
    (B : TopForger HashSpec C) (out : Tsig.PublicOutput) (st : Tsig.SignerState C)
    (hfix : ∀ i ∈ D.1, relabelKeys σ (st.dealer.keys i) = st.dealer.keys i) :
    callRunWith hash D makeTop answer B out (relabelSigner σ st) =
      callRunWith (relabelTsig σ hash) D makeTop' answer' B out st := by
  unfold callRunWith
  rw [show (relabelSigner σ st).dealer = relabelDealer σ st.dealer from rfl, hmake]
  refine bind_congr fun topValues => ?_
  obtain ⟨top, values⟩ := topValues
  dsimp only
  let calls : QueryImpl (unifSpec + HashSpec) (CallM C) := fun t =>
    StateT.mk fun flags => (·, (t :: flags.1, flags.2)) <$>
      QueryImpl.ofLift (unifSpec + HashSpec) (GameM HashSpec C) t
  let operators₁ : QueryImpl (Tsig.OperatorSpec C) (CallM C) := fun request =>
    StateT.lift (staticOperators (relabelTsig σ hash) request)
  let operators₂ : QueryImpl (Tsig.OperatorSpec C) (CallM C) := fun request =>
    StateT.lift (staticOperators hash request)
  let top₁ : QueryImpl (TopSessionSpec C) (CallM C) := fun request =>
    StateT.mk fun flags => StateT.mk fun st => do
      let ((value, bad), st) ← liftM (answer' values top st request)
      pure ((value, (flags.1, flags.2 || bad)), st)
  let top₂ : QueryImpl (TopSessionSpec C) (CallM C) := fun request =>
    StateT.mk fun flags => StateT.mk fun st => do
      let ((value, bad), st) ← liftM (answer values top st request)
      pure ((value, (flags.1, flags.2 || bad)), st)
  let impl₁ := calls + (operators₁ + top₁)
  let impl₂ := calls + (operators₂ + top₂)
  have hstep : ∀ t fl s, ((impl₂ t).run fl).run (relabelSigner σ s) =
      Prod.map id (relabelSigner σ) <$> ((impl₁ t).run fl).run s := by
    rintro (t | (request | request)) fl s
    · simp [impl₁, impl₂, calls]
    · simp [impl₁, impl₂, operators₁, operators₂, StateT.run_lift,
        staticOperators_relabelSigner σ hash hzero]
    · simp [impl₁, impl₂, top₁, top₂, hanswer]
      refine WriterT.ext _ _ ?_
      simp only [WriterT.run_map', liftM, monadLift, MonadLift.monadLift, WriterT.run_mk,
        Functor.map_map]
      rfl
  have hkey : (((do
        let coalition ← StateT.lift (corruptCoalition hash D)
        simulateQ impl₂ (B.main ⟨out.publicKey, top, coalition⟩) : CallM C Tsig.Forgery).run
          ([], false)).run (relabelSigner σ st)).run =
      (fun p => ((p.1.1, relabelSigner σ p.1.2), p.2)) <$> (((do
        let coalition ← StateT.lift (corruptCoalition (relabelTsig σ hash) D)
        simulateQ impl₁ (B.main ⟨out.publicKey, top, coalition⟩) : CallM C Tsig.Forgery).run
          ([], false)).run st).run := by
    rw [corruptCoalition_relabelTsig]
    simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, WriterT.run_bind']
    rw [run_corruptCoalition_relabelSigner σ hash D hzero st hfix, bind_map_left]
    simp only [map_bind]
    refine bind_congr fun p => ?_
    rw [run_simulateQ_map_inner impl₁ impl₂ (relabelSigner σ) hstep]
    simp only [WriterT.run_map', Functor.map_map]
    rfl
  simp only [impl₁, impl₂, calls, operators₁, operators₂, top₁, top₂] at hkey
  rw [hkey, bind_map_left]
  refine bind_congr fun p => ?_
  rw [checkForgery_relabelSigner]

/-- The run of the forger of Game 4 on the state with the dealer after `σ` is the run of Game 4 with
the hash calls after `σ`, when `σ` fixes `zeroSeed` and the keys of the coalition. -/
private theorem rowsCallRun_relabelSigner (σ : Seed → Seed) (hzero : σ zeroSeed = zeroSeed) (spare : Bool)
    (B : TopForger HashSpec C) (out : Tsig.PublicOutput) (st : Tsig.SignerState C)
    (hfix : ∀ i ∈ D.1, relabelKeys σ (st.dealer.keys i) = st.dealer.keys i) :
    callRunWith hash D
        (fun dealer => do
          let top ← dealerForgerTop hash spare dealer
          let pads ← samplePads
          pure (top, pads))
        (fun pads top => topFlagAnswerWith hash D (idealTopPart hash D pads (signatureTarget hash top))
          (dealerSearch hash) top) B out (relabelSigner σ st) =
      callRunWith (relabelTsig σ hash) D
        (fun dealer => do
          let top ← dealerForgerTop (relabelTsig σ hash) spare dealer
          let pads ← samplePads
          pure (top, pads))
        (fun pads top => topFlagAnswerWith (relabelTsig σ hash) D
          (idealTopPart (relabelTsig σ hash) D pads (signatureTarget (relabelTsig σ hash) top))
          (dealerSearch (relabelTsig σ hash)) top) B out st :=
  callRunWith_relabelSigner hash D σ hzero _ _ _ _
    (fun dealer => by simp only [dealerForgerTop_relabelDealer])
    (fun pads top st request => rowsAnswer_relabelSigner σ hash D hzero pads top st request) B out st hfix

variable {D} in
/-- The run of the forger of Game 4 on the merged keys is the run of Game 4 on the placeholders with
the hash calls after the map of the placeholders. -/
private theorem rowsCallRun_mergePriv {u : {n : KeyName C // Hidden D n} → Seed} {w : SeedPriv C}
    (v : SeedPriv C) (hu : TopPlaceholders D w u) (spare : Bool) (B : TopForger HashSpec C)
    (out : Tsig.PublicOutput) (publicParam : PublicParam) (top : Tsig.TopTree) :
    callRunWith hash D
        (fun dealer => do
          let top ← dealerForgerTop hash spare dealer
          let pads ← samplePads
          pure (top, pads))
        (fun pads top => topFlagAnswerWith hash D (idealTopPart hash D pads (signatureTarget hash top))
          (dealerSearch hash) top) B out
        ⟨⟨publicParam, (mergePriv D w v).term, (mergePriv D w v).pair, top⟩, ∅, fun _ => none,
          fun _ => none⟩ =
      callRunWith (relabelTsig (topPlaceMap D u v) hash) D
        (fun dealer => do
          let top ← dealerForgerTop (relabelTsig (topPlaceMap D u v) hash) spare dealer
          let pads ← samplePads
          pure (top, pads))
        (fun pads top => topFlagAnswerWith (relabelTsig (topPlaceMap D u v) hash) D
          (idealTopPart (relabelTsig (topPlaceMap D u v) hash) D pads
            (signatureTarget (relabelTsig (topPlaceMap D u v) hash) top))
          (dealerSearch (relabelTsig (topPlaceMap D u v) hash)) top) B out
        ⟨⟨publicParam, (mergePriv D w (placePriv D u)).term, (mergePriv D w (placePriv D u)).pair, top⟩,
          ∅, fun _ => none, fun _ => none⟩ := by
  let placeDealer : Tsig.Dealer C :=
    ⟨publicParam, (mergePriv D w (placePriv D u)).term, (mergePriv D w (placePriv D u)).pair, top⟩
  have hstate : (⟨⟨publicParam, (mergePriv D w v).term, (mergePriv D w v).pair, top⟩, ∅,
      fun _ => none, fun _ => none⟩ : Tsig.SignerState C) =
      relabelSigner (topPlaceMap D u v) ⟨placeDealer, ∅, fun _ => none, fun _ => none⟩ := by
    simp only [relabelSigner, placeDealer, relabelDealer_placePriv v hu]
  have hzero : topPlaceMap D u v zeroSeed = zeroSeed := topPlaceMap_of_forall_ne D u v hu.2.2
  have hfix : ∀ i ∈ D.1, relabelKeys (topPlaceMap D u v) (placeDealer.keys i) = placeDealer.keys i :=
    fun i hi => relabelKeys_placePriv_of_mem v hu publicParam top hi
  rw [hstate]
  exact rowsCallRun_relabelSigner hash D (topPlaceMap D u v) hzero spare B out
    ⟨placeDealer, ∅, fun _ => none, fun _ => none⟩ hfix

variable {D} in
/-- **Game 4 on the placeholders.** The rest of Game 4 on the merged keys is the rest of Game 4 on
the placeholders with the hash calls after the map of the placeholders. The hit flag is the event
that a hash call of the forger is at a hidden input of the dealer on the merged keys. -/
private theorem rowsHitBody_placePriv {u : {n : KeyName C // Hidden D n} → Seed} {w : SeedPriv C}
    (v : SeedPriv C) (hu : TopPlaceholders D w u) (B : TopForger HashSpec C)
    (publicParam : BitVec 128) :
    rowsHitBody D B publicParam (mergePriv D w v).term (mergePriv D w v).pair = (do
      let top ← Tsig.topTree (relabelTsig (topPlaceMap D u v) (Tsig.romHash C)) (Tsig.lanes2 publicParam)
        (mergePriv D w (placePriv D u)).term
      let calls ← callRunWith (relabelTsig (topPlaceMap D u v) (Tsig.romHash C)) D
        (fun dealer => do
          let top ← dealerForgerTop (relabelTsig (topPlaceMap D u v) (Tsig.romHash C)) true dealer
          let pads ← samplePads
          pure (top, pads))
        (fun pads top => topFlagAnswerWith (relabelTsig (topPlaceMap D u v) (Tsig.romHash C)) D
          (idealTopPart (relabelTsig (topPlaceMap D u v) (Tsig.romHash C)) D pads
            (signatureTarget (relabelTsig (topPlaceMap D u v) (Tsig.romHash C)) top))
          (dealerSearch (relabelTsig (topPlaceMap D u v) (Tsig.romHash C))) top) B
        ⟨⟨top.root, Tsig.lanes2 publicParam⟩, top⟩
        ⟨⟨Tsig.lanes2 publicParam, (mergePriv D w (placePriv D u)).term,
          (mergePriv D w (placePriv D u)).pair, top⟩, ∅, fun _ => none, fun _ => none⟩
      let dealer : Tsig.Dealer C :=
        ⟨Tsig.lanes2 publicParam, (mergePriv D w v).term, (mergePriv D w v).pair, top⟩
      pure (decide (KeyCollision dealer), decide (∃ t ∈ calls, IsHiddenCall D dealer t))) := by
  rw [topTree_placePriv v hu]
  unfold rowsHitBody rowsHitRun
  refine bind_congr fun top => ?_
  rw [hitRunWith_eq_map_callRunWith,
    rowsCallRun_mergePriv (Tsig.romHash C) v hu true B _ (Tsig.lanes2 publicParam) top,
    bind_map_left]

variable {D} in
/-- A hash call at a hidden input of the dealer on the merged keys is a call at `topEnc D v x`. -/
private theorem exists_topEnc_of_isHiddenCall (v : SeedPriv C) {w : SeedPriv C} (publicParam : PublicParam)
    (top : Tsig.TopTree) {t : (unifSpec + HashSpec).Domain}
    (ht : IsHiddenCall D ⟨publicParam, (mergePriv D w v).term, (mergePriv D w v).pair, top⟩ t) :
    ∃ x, t = Sum.inr (topEnc D v x) := by
  rcases t with t | input
  · exact ht.elim
  · obtain ⟨x, hx⟩ := exists_topEnc_of_isHiddenInput v publicParam top ht
    exact ⟨x, by rw [hx]⟩

/-- The top tree and the hash calls of the forger in Game 4 on the placeholders `u`, with the hash
calls after the map of the placeholders to the private values `v`. -/
def topPlaceCalls (B : TopForger HashSpec C) (publicParam : BitVec 128) (w : SeedPriv C)
    (u : {n : KeyName C // Hidden D n} → Seed) (v : SeedPriv C) :
    OracleComp (unifSpec + HashSpec) (Tsig.TopTree × List (unifSpec + HashSpec).Domain) := do
  let top ← Tsig.topTree (relabelTsig (topPlaceMap D u v) (Tsig.romHash C)) (Tsig.lanes2 publicParam)
    (mergePriv D w (placePriv D u)).term
  let calls ← callRunWith (relabelTsig (topPlaceMap D u v) (Tsig.romHash C)) D
    (fun dealer => do
      let top ← dealerForgerTop (relabelTsig (topPlaceMap D u v) (Tsig.romHash C)) true dealer
      let pads ← samplePads
      pure (top, pads))
    (fun pads top => topFlagAnswerWith (relabelTsig (topPlaceMap D u v) (Tsig.romHash C)) D
      (idealTopPart (relabelTsig (topPlaceMap D u v) (Tsig.romHash C)) D pads
        (signatureTarget (relabelTsig (topPlaceMap D u v) (Tsig.romHash C)) top))
      (dealerSearch (relabelTsig (topPlaceMap D u v) (Tsig.romHash C))) top) B
    ⟨⟨top.root, Tsig.lanes2 publicParam⟩, top⟩
    ⟨⟨Tsig.lanes2 publicParam, (mergePriv D w (placePriv D u)).term,
      (mergePriv D w (placePriv D u)).pair, top⟩, ∅, fun _ => none, fun _ => none⟩
  pure (top, calls)

variable {D} in
/-- With no key collision, a hit of Game 4 on the merged keys is a hash call of the forger at a
hidden input `topEnc D v x` in Game 4 on the placeholders. -/
private theorem prEvent_rowsHitBody_le_topPlaceCalls {u : {n : KeyName C // Hidden D n} → Seed}
    {w : SeedPriv C} (v : SeedPriv C) (hu : TopPlaceholders D w u) (B : TopForger HashSpec C)
    (publicParam : BitVec 128) (cache : HashSpec.QueryCache) :
    Pr{let z ← (simulateQ HashSpec.romImpl
        (rowsHitBody D B publicParam (mergePriv D w v).term (mergePriv D w v).pair)).run' cache}[
          z.1 = false ∧ z.2 = true] ≤
      Pr{let y ← (simulateQ HashSpec.romImpl (topPlaceCalls D B publicParam w u v)).run' cache}[
          ∃ x, Sum.inr (topEnc D v x) ∈ y.2] := by
  let dealerOf : Tsig.TopTree → Tsig.Dealer C := fun top =>
    ⟨Tsig.lanes2 publicParam, (mergePriv D w v).term, (mergePriv D w v).pair, top⟩
  let f : Tsig.TopTree × List (unifSpec + HashSpec).Domain → Bool × Bool := fun y =>
    (decide (KeyCollision (dealerOf y.1)), decide (∃ t ∈ y.2, IsHiddenCall D (dealerOf y.1) t))
  have hbody : rowsHitBody D B publicParam (mergePriv D w v).term (mergePriv D w v).pair =
      f <$> topPlaceCalls D B publicParam w u v := by
    rw [rowsHitBody_placePriv v hu B publicParam]
    simp only [topPlaceCalls, map_bind, map_pure, f, dealerOf]
  have hrun : (simulateQ HashSpec.romImpl (f <$> topPlaceCalls D B publicParam w u v)).run' cache =
      f <$> (simulateQ HashSpec.romImpl (topPlaceCalls D B publicParam w u v)).run' cache := by
    rw [simulateQ_map, StateT.run'_eq, StateT.run'_eq, StateT.run_map, Functor.map_map,
      Functor.map_map]
  rw [hbody, hrun]
  refine le_of_eq_of_le ?_ (prEvent_mono_of_support _ (fun y => (f y).1 = false ∧ (f y).2 = true)
    _ fun y _ hy => ?_)
  · simp
  · obtain ⟨t, ht, hhid⟩ := of_decide_eq_true hy.2
    obtain ⟨x, rfl⟩ := exists_topEnc_of_isHiddenCall v _ y.1 hhid
    exact ⟨x, ht⟩

variable (Th : HashInput → HashOutput)

/-- **The named run of Game 4.** For each table `u` of placeholders, one computation in the world
with hidden calls has at most `q` charged calls, logs each of its outputs in `topDset`, and under the
private values `v` it is the list of the hash inputs of the forger in Game 4 on the placeholders. -/
def TopNamedCalls : Prop :=
  ∀ (B : TopForger HashSpec C) (q : ℕ),
    (∀ out, IsQueryBoundP (B.main out) (IsTopForgerHash HashSpec C) q) →
    ∀ u : SeedPriv C → {n : KeyName C // Hidden D n} → Seed,
      ∃ oa : BitVec 128 → SeedPriv C → OracleComp (DeriveSpec (TopX C D)) (List HashInput),
        (∀ publicParam w, IsQueryBoundP (oa publicParam w) (TopCharged D w) q) ∧
        (∀ publicParam w, ∀ z ∈ support ((simulateQ (deriveIdealImpl (topDset D w))
            (oa publicParam w)).run ⟨baseCache Th, ∅, []⟩), ∀ t ∈ z.1, t ∈ topDset D w →
              t ∈ z.2.log) ∧
        ∀ publicParam w v, TopPlaceholders D w (u w) →
          simulateQ (deriveNamedImpl (topEnc D v)) (oa publicParam w) =
            (fun y => y.2.filterMap Sum.getRight?) <$> topPlaceCalls D B publicParam w (u w) v

/-- The lift of the rest of Game 4 from its named run, within the quorum encoding limit. -/
private theorem topBodyLift_of_namedCalls (hn : C.n ≤ 32) (h : TopNamedCalls D Th) : TopBodyLift D Th := by
  intro B q hq
  let u : SeedPriv C → {n : KeyName C // Hidden D n} → Seed := fun w =>
    Classical.choose (exists_topPlaceholders D hn w)
  have hu : ∀ w, TopPlaceholders D w (u w) := fun w =>
    Classical.choose_spec (exists_topPlaceholders D hn w)
  obtain ⟨oa, hcount, hlog, heq⟩ := h B q hq u
  refine ⟨oa, hcount, hlog, fun publicParam w v _ => ?_⟩
  refine (prEvent_rowsHitBody_le_topPlaceCalls v (hu w) B publicParam (baseCache Th)).trans ?_
  let g : Tsig.TopTree × List (unifSpec + HashSpec).Domain → List HashInput := fun y =>
    y.2.filterMap Sum.getRight?
  let R := (simulateQ HashSpec.romImpl (topPlaceCalls D B publicParam w (u w) v)).run (baseCache Th)
  have hreal : (simulateQ (deriveRealImpl (topEnc D v)) (oa publicParam w)).run (baseCache Th) =
      Prod.map g id <$> R := by
    rw [← simulateQ_romImpl_deriveNamedImpl, heq publicParam w v (hu w), simulateQ_map,
      StateT.run_map]
    rfl
  rw [hreal, StateT.run'_eq]
  refine le_of_eq_of_le ?_ (le_of_le_of_eq (prEvent_mono_of_support R
    (fun p => ∃ x, Sum.inr (topEnc D v x) ∈ p.1.2) (fun p => ∃ t ∈ g p.1, ∃ x, topEnc D v x = t)
    fun p _ ⟨x, hx⟩ => ⟨topEnc D v x, List.mem_filterMap.2 ⟨Sum.inr _, hx, rfl⟩, x, rfl⟩) ?_)
  · simp [R]
  · simp

/-- The named run supplies the hidden query bound within the quorum encoding limit. -/
theorem topHiddenCallBound_of_namedCalls (hn : C.n ≤ 32) (h : ∀ D : Coalition C, TopNamedCalls D Th) :
    TopHiddenCallBound (C := C) Th :=
  topHiddenCallBound_of_bodyLift Th hn fun D => topBodyLift_of_namedCalls D Th hn (h D)

end ThresholdLeanXmss.Dkg.TreeGeneration
