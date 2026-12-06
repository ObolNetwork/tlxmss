module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.JointPads
public import ThresholdLeanXmssDkg.Proofs.TopSigning.Simulation.Log

/-!
# Running the forger with the two operator handlers

Continuations can observe the forger output, the binding flag and the operator log used by the
forgery test.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.JointDistribution

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec
open ThresholdLeanXmss.Reduction.MapMonad

attribute [local instance] Classical.propDecidable
attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} (f : Table) (d : Tsig.Dealer C)

section

section

variable (D : Coalition C)

/-- The one cache entry touched by an eligible top request. -/
def afterTop (st : Tsig.SignerState C) : TopRequest C → Tsig.SignerState C
  | .round1 i J b | .round2 i J b _ =>
      if i ∈ D.1 ∨ i ∉ J.1 then st else remember f d st b

/-- Reading a saved tree preserves the state fields used by other requests. -/
theorem afterTop_fields (st : Tsig.SignerState C) (hs : Stored f d st) (q : TopRequest C) :
    Stored f d (afterTop f d D st q) ∧ (afterTop f d D st q).corrupt = st.corrupt ∧
      (afterTop f d D st q).bound = st.bound := by
  cases q <;> simp only [afterTop] <;> split <;> exact ⟨by first | exact hs | exact stored_remember f d hs _, rfl, rfl⟩

/-- The top session answer with the simulated parts, the public rows and the dealer's search. -/
abbrev rowsAnswer (top : GenTree) (pads : CellPadIndex C → Digest) :=
  topFlagAnswerWith (Tsig.romHash C) D (idealTopPart (Tsig.romHash C) D pads
    (signatureTarget (Tsig.romHash C) top)) (dealerSearch (Tsig.romHash C)) top

/-- All top requests give the same response and binding bit. -/
theorem fixed_top (top : GenTree) (pads : CellPadIndex C → Digest) (st : Tsig.SignerState C)
    (hs : Stored f d st) (q : TopRequest C) :
    Fixed f (rowsAnswer D top pads st q) =
      (fun v => (v, afterTop f d D st q)) <$>
        Fixed f (simulatedTopAnswer (Tsig.romHash C) D (dealt f d D top pads) d.publicParam q) := by
  let data := dealt f d D top pads
  have hb (b : Key) : data.bottom b = (tree f d b).map (fun t => (t, opening f d b)) := rfl
  have hpub : data.top = top := rfl
  change _ = _ <$> Fixed f (simulatedTopAnswer _ _ data _ _)
  cases q with
  | round1 i J b =>
    simp only [rowsAnswer, topFlagAnswerWith, topAnswerWith, simulatedTopAnswer, afterTop]
    split
    · simp
    · simp only [Fixed, simulateQ_map, simulateQ_bind, fixed_bottomOnce f d st hs b, pure_bind, hb]
      cases ht : tree f d b with
      | none => simp
      | some t =>
        have hp := part_randomizer f d D top pads (remember f d st b) hs.1 b t ht J i
        simp only [Option.map_some, simulateQ_bind, simulateQ_pure, map_bind, map_pure, hp, data]
  | round2 i J b parts =>
    simp only [rowsAnswer, topFlagAnswerWith, simulatedTopAnswer, afterTop]
    split
    · simp
    · simp only [Fixed, simulateQ_bind, fixed_bottomOnce f d st hs b, pure_bind, hb]
      cases ht : tree f d b with
      | none => simp
      | some t =>
        let s := remember f d st b
        have hd : s.dealer = d := hs.1
        have hp := part_randomizer f d D top pads s hd b t ht J i
        have hr := round2 f d D top pads s hd b t ht J i parts
        change Fixed f (do
            let ρ ← Tsig.F (Tsig.romHash C) s.dealer.seeds (.randomizer .top (topKey b))
            let bad ← bindingEvent (Tsig.romHash C) (idealTopPart (Tsig.romHash C) D pads
              (signatureTarget (Tsig.romHash C) top) s i J b t) s.dealer.publicParam J i top b parts ρ
            let v ← topSignRound2 (Tsig.romHash C) (idealTopPart (Tsig.romHash C) D pads
              (signatureTarget (Tsig.romHash C) top) s i J b t) (dealerSearch (Tsig.romHash C) s b t)
              s.dealer.publicParam J i top b parts
            pure ((v, bad), s)) = _
        simp only [hd, Fixed, simulateQ_bind, simulateQ_pure, fixed_F f d b, pure_bind,
          bindingEvent, bind_assoc, hp, hr, hpub, map_bind, map_pure, Option.map_some, data]
        rfl

end

section

/-- The two operators differ only in which correct tree results they have cached. -/
structure Agree (s r : Tsig.SignerState C) : Prop where
  left : Stored f d s
  right : Stored f d r
  corrupt : s.corrupt = r.corrupt
  bound : s.bound = r.bound

private theorem once_eq (st : Tsig.SignerState C) (hs : Stored f d st) (b : Key) :
    (Tsig.bottomOnce (Tsig.tableHash C f) st b).run = (tree f d b, remember f d st b) := by
  unfold Tsig.bottomOnce
  cases hv : st.trees b with
  | some v => simp [remember, ← hs.2 b v hv, ← hv, Function.update_eq_self]
  | none => simp [remember, tree, hs.1]

/-- Forwarding any signing request preserves the released response, leaf locks
and cache consistency. This also covers a repeat request after a failed tree build. -/
theorem answer_agree (s r : Tsig.SignerState C) (h : Agree f d s r) (q : Tsig.Request C) :
    let x := (Tsig.answer (Tsig.tableHash C f) s q).run
    let y := (Tsig.answer (Tsig.tableHash C f) r q).run
    x.1 = y.1 ∧ Agree f d x.2 y.2 := by
  have hd : s.dealer = r.dealer := h.left.1.trans h.right.1.symm
  have hu (b : Key) : Agree f d (remember f d s b) (remember f d r b) :=
    ⟨stored_remember f d h.left b, stored_remember f d h.right b, h.corrupt, h.bound⟩
  cases q with
  | corrupt i =>
    simp only [Tsig.answer, h.corrupt]
    split
    · exact ⟨rfl, h⟩
    · exact ⟨by rw [hd]; rfl, h.left, h.right, rfl, h.bound⟩
  | tree b =>
    simp only [Tsig.answer, Id.run_bind, once_eq f d s h.left, once_eq f d r h.right]
    cases tree f d b with
    | none => exact ⟨rfl, hu b⟩
    | some t => exact ⟨by simp [remember, hd]; rfl, hu b⟩
  | round1 i J e m =>
    simp only [Tsig.answer, h.corrupt, h.bound]
    split
    · exact ⟨rfl, h⟩
    · exact ⟨by simp [hd]; rfl, h.left, h.right, rfl, rfl⟩
  | round2 i J e m parts =>
    simp only [Tsig.answer, h.corrupt, h.bound]
    split
    · exact ⟨rfl, h⟩
    · simp only [Id.run_bind, once_eq f d s h.left, once_eq f d r h.right]
      cases tree f d (Tsig.treeOf e) with
      | none => exact ⟨rfl, hu _⟩
      | some t => exact ⟨by simp [remember, hd]; rfl, hu _⟩

/-- The log of operator requests and their answers. -/
abbrev Log (C : Committee) := QueryLog (Tsig.OperatorSpec C)

/-- The operator log after removing tree requests, which release no operator. -/
def releases (l : Log C) := l.filter fun e => !Signing.IsTreeEntry e

/-- The forgery test agrees on logs with the same entries after tree requests are removed. -/
theorem check_log (out : Tsig.PublicOutput) (st : Tsig.SignerState C) (a : Tsig.Forgery)
    (l r : Log C) (h : releases l = releases r) :
    Tsig.checkForgery (Tsig.scheme C (Tsig.romHash C)) out st (a, l) =
      Tsig.checkForgery (Tsig.scheme C (Tsig.romHash C)) out st (a, r) := by
  have eq := congrArg (fun log => Tsig.signersAt log a.signature.leafIndex a.message) h
  simp only [releases, Signing.signersAt_filter_not_tree] at eq
  simp only [Tsig.checkForgery, eq]

end

end

section

/-- The coins, byte oracle, operator requests and top sessions available to the forger. -/
abbrev ForgerSpec (C : Committee) := (unifSpec + HashSpec) + (Tsig.OperatorSpec C + TopSessionSpec C)
/-- The signing game with the byte oracle, operator state and request log. -/
abbrev Game (C : Committee) := GameM HashSpec C
/-- The output, flags, operator state and log of a forger run. -/
abbrev RunOut (C : Committee) (F α : Type) := ((α × F) × Tsig.SignerState C) × Log C

/-- Evaluate a forger run at the fixed table from the given flags and operator state. -/
def run {F α : Type} (x : StateT F (Game C) α) (flags : F) (s : Tsig.SignerState C) :
    ProbComp (RunOut C F α) := Fixed f (((x.run flags).run s).run)

/-- Simulating one lifted game computation through the signing oracle preserves
its value and produces no operator log. -/
def outer (C : Committee) : QueryImpl ((unifSpec + HashSpec) + Tsig.OperatorSpec C) (Game C) :=
  QueryImpl.ofLift (unifSpec + HashSpec) (Game C) + Tsig.operatorOracle (Tsig.scheme C (Tsig.romHash C))

/-- Simulation forwards coin and hash computations to the signing game. -/
theorem outer_lift {α : Type} (x : OracleComp (unifSpec + HashSpec) α) :
    simulateQ (outer C) (ReductionM.lift x) = (liftM x : Game C α) := by
  induction x using OracleComp.inductionOn with
  | pure a =>
    refine StateT.ext fun st => WriterT.ext _ _ ?_
    simp [ReductionM.lift, StateT.run_monadLift]
  | query_bind q k ih =>
    simp only [ReductionM.lift, liftComp_bind, simulateQ_bind]
    refine (bind_congr (fun u => ih u)).trans ?_
    refine StateT.ext fun st => WriterT.ext _ _ ?_
    have hstep : simulateQ (outer C) (liftComp (liftM ((unifSpec + HashSpec).query q) : OracleComp (unifSpec + HashSpec) _) _) = QueryImpl.ofLift (unifSpec + HashSpec) (Game C) q := by
      cases q <;> simp [liftComp_def, outer, QueryImpl.ofLift] <;> rfl
    rw [hstep]
    simp [QueryImpl.ofLift, StateT.run_monadLift, StateT.run_bind,
      map_bind, bind_map_left]
    change (((fun a => (a, ([] : Log C))) <$> (liftM ((unifSpec + HashSpec).query q) : OracleComp (unifSpec + HashSpec) _)) >>= _) = _
    rw [bind_map_left]

/-- Simulation answers an operator request with the signing oracle. -/
theorem outer_query (q : Tsig.Request C) : simulateQ (outer C) (operatorQuery q) =
    Tsig.operatorOracle (Tsig.scheme C (Tsig.romHash C)) q := by
  simp [outer, operatorQuery, HasQuery.instOfMonadLift_query]

/-- The handler of the game with public rows, simulated parts and event flags. -/
def leftImpl (D : Coalition C) (top : GenTree) (pads : CellPadIndex C → Digest) :=
  flagImpl (Tsig.romHash C) D (fun p t => rowsAnswer D t p) d pads top

/-- The handler of the reduction with its saved tree answers and binding flag. -/
def rightImpl (D : Coalition C) (data : Dealt C) (p : PublicParam) :
    QueryImpl (ForgerSpec C) (StateT Bool (Game C)) :=
  fun q => StateT.mapHom (σ := Bool) (simulateQ' (outer C))
    (topReductionImpl (Tsig.romHash C) D data p q)

/-- Running the reduction through the signing oracle equals running the combined handler. -/
theorem right_run {α : Type} (D : Coalition C) (data : Dealt C) (p : PublicParam)
    (o : OracleComp (ForgerSpec C) α) (bad : Bool) :
    simulateQ (outer C) ((simulateQ (topReductionImpl (Tsig.romHash C) D data p) o).run bad) =
      (simulateQ (rightImpl D data p) o).run bad := by
  change ((StateT.mapHom (σ := Bool) (simulateQ' (outer C)))
    (simulateQ (topReductionImpl (Tsig.romHash C) D data p) o)).run bad = _
  rw [simulateQ_natural]
  rfl

/-- The observations of one step, including enough of both operator states to
continue with the next request. -/
structure Related {α : Type} (x : RunOut C (Bool × Bool) α) (y : RunOut C Bool α) : Prop where
  value : x.1.1.1 = y.1.1.1
  flag : x.1.1.2.2 = y.1.1.2
  states : Agree f d x.1.2 y.1.2
  log : releases x.2 = releases y.2

/-- Two computations agree in every continuation observing related results. -/
def Steps {α : Type} (x : StateT (Bool × Bool) (Game C) α) (y : StateT Bool (Game C) α) : Prop :=
  ∀ (s r : Tsig.SignerState C), Agree f d s r → ∀ (hit bad : Bool)
    {β : Type} (kl : RunOut C (Bool × Bool) α → ProbComp β) (kr : RunOut C Bool α → ProbComp β),
    (∀ l r, Related f d l r → kl l = kr r) →
    (run f x (hit, bad) s >>= kl) = (run f y bad r >>= kr)

private theorem steps_pure {α : Type} (a : α) : Steps f d (pure a) (pure a) := by
  intro s r h hit bad β kl kr hk
  simp only [run, Fixed, StateT.run_pure, WriterT.run_pure', simulateQ_pure, pure_bind]
  exact hk _ _ ⟨rfl, rfl, h, rfl⟩

private theorem run_bind {F α β : Type} (x : StateT F (Game C) α) (k : α → StateT F (Game C) β)
    (flags : F) (s : Tsig.SignerState C) :
    run f (x >>= k) flags s = run f x flags s >>= fun z =>
      (fun w => (w.1, z.2 ++ w.2)) <$> run f (k z.1.1.1) z.1.1.2 z.1.2 := by
  simp only [run, Fixed, StateT.run_bind, WriterT.run_bind', simulateQ_bind, simulateQ_map]
  rfl

private theorem steps_bind {α β : Type} {x : StateT (Bool × Bool) (Game C) α} {y : StateT Bool (Game C) α}
    {g : α → StateT (Bool × Bool) (Game C) β} {k : α → StateT Bool (Game C) β}
    (hx : Steps f d x y) (hg : ∀ a, Steps f d (g a) (k a)) : Steps f d (x >>= g) (y >>= k) := by
  intro s r h hit bad γ kl kr hk
  simp only [run_bind, bind_assoc, bind_map_left]
  apply hx s r h hit bad
  rintro ⟨⟨⟨a, hit', bad'⟩, s'⟩, l⟩ ⟨⟨⟨b, bad''⟩, r'⟩, l'⟩ ⟨hv, hf, hs, hl⟩
  dsimp only at hv hf hs hl ⊢
  subst b
  subst bad''
  refine hg a s' r' hs hit' bad' _ _ fun w w' hw => ?_
  exact hk _ _ ⟨hw.value, hw.flag, hw.states, by
    simpa only [releases, List.filter_append] using congrArg₂ (fun (a b : Log C) => a ++ b) hl hw.log⟩

/-- The one-request comparison extends to every adaptive computation of the
forger by the query induction principle of VCVio. -/
theorem steps_simulate {ι α : Type} {spec : OracleSpec ι}
    (l : QueryImpl spec (StateT (Bool × Bool) (Game C)))
    (r : QueryImpl spec (StateT Bool (Game C))) (h : ∀ q, Steps f d (l q) (r q))
    (o : OracleComp spec α) : Steps f d (simulateQ l o) (simulateQ r o) := by
  induction o using OracleComp.inductionOn with
  | pure a => simpa only [simulateQ_pure] using steps_pure f d a
  | query_bind q k ih =>
    simpa only [simulateQ_bind, simulateQ_spec_query] using steps_bind f d (h q) ih

end

end ThresholdLeanXmss.Dkg.TreeGeneration.JointDistribution
