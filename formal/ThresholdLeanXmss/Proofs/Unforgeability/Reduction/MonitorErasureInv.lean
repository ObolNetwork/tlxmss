module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.MonitorErasureStep

/-!
# The run with the monitor keeps its invariant and its stop

Each step of the code of `D` with the monitor keeps the seeds of the dealer and keeps a stop once it
is set. It also keeps a table value at each randomizer point of each built bottom tree.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.MonitorErasureProof

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open ThresholdLeanXmss.Tprf
open Tsig (Point PublicOutput OperatorSpec SignerState Dealer)

-- Unfolding the tree height would build the whole tree.
attribute [local irreducible] LAYER_HEIGHT

variable {C : Committee}

/-- The output of a lift into the state monad of the operators keeps that state. -/
theorem lift_keeps {α : Type} (x : OracleComp (DistinguisherSpec C) α) (ms : MonitorState C) (s : FullState C) :
    ∀ y ∈ support ((simulateQ full ((monadLift x : MonitorM C α).run ms)).run s),
      y.1.2 = ms ∧ Extends (tableOf s) (tableOf y.2) := by
  intro y hy
  refine ⟨?_, full_extends _ s y hy⟩
  rw [StateT.run_monadLift, monadLift_self] at hy
  obtain ⟨w, -, hy⟩ := mem_full_bind hy
  rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
  rw [hy]

/-- The facts of a step of the operators that `Inv` needs. -/
def Keeps (sg : SignerState C) (sg' : SignerState C) (s' : FullState C) : Prop :=
  sg'.dealer = sg.dealer ∧ TreesFilled sg' s'

theorem answerWith_keeps (publicParam : PublicParam) (sg : SignerState C) (s : FullState C)
    (hseeds : sg.dealer.seeds = valueSeeds C) (hfilled : TreesFilled sg s) (request : Tsig.Request C)
    (hreq : ∀ i J leafIndex message parts, request ≠ .round2 i J leafIndex message parts) :
    ∀ w ∈ support ((simulateQ full (answerWith (hashD C) shareD (keysD publicParam) sg request)).run s),
      Keeps sg w.1.2 w.2 := by
  intro w hw
  cases request with
  | corrupt i =>
      simp only [answerWith] at hw
      split_ifs at hw
      · rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw
        subst hw
        exact ⟨rfl, hfilled⟩
      · obtain ⟨y, hy, hw⟩ := mem_full_bind hw
        have hext := full_extends _ s y hy
        rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw
        subst hw
        exact ⟨rfl, hfilled.mono hext⟩
  | tree b =>
      simp only [answerWith] at hw
      obtain ⟨y, hy, hw⟩ := mem_full_bind hw
      obtain ⟨-, hy₁, hy₂, -, -⟩ := bottomOnce_facts sg b s hseeds hfilled y hy
      obtain ⟨⟨tree, sg'⟩, s'⟩ := y
      cases tree with
      | none =>
          rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw
          subst hw
          exact ⟨hy₂, hy₁⟩
      | some tree =>
          obtain ⟨y', hy', hw⟩ := mem_full_bind hw
          have hext := full_extends _ _ y' hy'
          rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw
          subst hw
          exact ⟨hy₂, hy₁.mono hext⟩
  | round1 i J leafIndex message =>
      simp only [answerWith] at hw
      split_ifs at hw
      · rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw
        subst hw
        exact ⟨rfl, hfilled⟩
      · obtain ⟨y, hy, hw⟩ := mem_full_bind hw
        have hext := full_extends _ s y hy
        rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw
        subst hw
        exact ⟨rfl, hfilled.mono hext⟩
  | round2 i J leafIndex message parts => exact absurd rfl (hreq i J leafIndex message parts)

/-- A step of the operators that keeps the signer state. -/
def SignerFixed {α : Type} (m : MonitorM C α) : Prop :=
  ∀ ms, ∀ y ∈ support (m.run ms), y.2.signer = ms.signer

theorem SignerFixed.pure' {α : Type} (a : α) : SignerFixed (pure a : MonitorM C α) := by
  intro ms y hy
  rw [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
  rw [hy]

theorem SignerFixed.bind' {α β : Type} {x : MonitorM C α} {f : α → MonitorM C β} (hx : SignerFixed x)
    (hf : ∀ a, SignerFixed (f a)) : SignerFixed (x >>= f) := by
  intro ms y hy
  rw [StateT.run_bind, mem_support_bind_iff] at hy
  obtain ⟨w, hw, hy⟩ := hy
  exact (hf w.1 w.2 y hy).trans (hx ms w hw)

theorem SignerFixed.lift {α : Type} (x : OracleComp (DistinguisherSpec C) α) :
    SignerFixed (monadLift x : MonitorM C α) := by
  intro ms y hy
  rw [snd_of_mem_support_lift x ms hy]

theorem SignerFixed.modify_stop (stop : Option (LeafIndex × Digest)) :
    SignerFixed (modify fun st : MonitorState C => { st with stop := stop }) := by
  intro ms y hy
  rw [StateT.run_modify, support_pure, Set.mem_singleton_iff] at hy
  rw [hy]

theorem SignerFixed.ite' {α : Type} (p : Prop) [Decidable p] {x y : MonitorM C α} (hx : SignerFixed x)
    (hy : SignerFixed y) : SignerFixed (if p then x else y) := by
  split_ifs
  · exact hx
  · exact hy

theorem fst_mem_support_full {α : Type} (d : OracleComp (DistinguisherSpec C) α) (s : FullState C)
    {y : α × FullState C} (hy : y ∈ support ((simulateQ full d).run s)) : y.1 ∈ support d := by
  refine support_simulateQ_run'_subset (n := ProbComp) full d s ?_
  rw [StateT.run'_eq, support_map]
  exact ⟨y, hy, rfl⟩

theorem answerMonitored_round2_keeps (publicParam : PublicParam) (i : C.Party) (J : C.Quorum)
    (leafIndex : LeafIndex) (message : Message) (parts : C.Party → Digest) (ms : MonitorState C) (s : FullState C)
    (hinv : Inv (ms, s)) :
    ∀ y ∈ support ((simulateQ full ((answerMonitored publicParam (.round2 i J leafIndex message parts)).run ms)).run s),
      Keeps ms.signer y.1.2.signer y.2 := by
  intro y hy
  by_cases hg : i ∈ ms.signer.corrupt ∨ i ∉ J.1 ∨ ms.signer.bound leafIndex ≠ some message
  · rw [answerMonitored_round2_refused _ _ _ _ _ _ _ hg, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hy
    subst hy
    exact ⟨rfl, hinv.2⟩
  simp only [answerMonitored, StateT.run_bind, StateT.run_get, pure_bind] at hy
  simp only [hg, ite_false, StateT.run_bind, StateT.run_monadLift, bind_assoc, pure_bind, StateT.run_modify,
    simulateQ_bind, StateT.run_bind, monadLift_self, mem_support_bind_iff] at hy
  obtain ⟨w, hw, hy⟩ := hy
  obtain ⟨-, hfilled, hdealer, -, -⟩ := bottomOnce_facts _ _ s hinv.1 hinv.2 w hw
  have hext := full_extends _ _ y hy
  have hsigner : y.1.2.signer = w.1.2 := by
    refine (?_ : SignerFixed _) _ _ (fst_mem_support_full _ _ hy)
    split
    · exact SignerFixed.pure' _
    · refine SignerFixed.bind' (SignerFixed.lift _) fun own => SignerFixed.bind' (SignerFixed.lift _) fun c =>
        SignerFixed.bind' (SignerFixed.lift _) fun genuine => ?_
      exact SignerFixed.ite' _ (SignerFixed.bind' (SignerFixed.modify_stop _) fun _ => SignerFixed.pure' _)
        (SignerFixed.lift _)
  rw [hsigner]
  exact ⟨hdealer, hfilled.mono hext⟩

theorem answerPlain_run (publicParam : PublicParam) (request : Tsig.Request C) (ms : MonitorState C) :
    (answerPlain publicParam request).run ms =
      answerWith (hashD C) shareD (keysD publicParam) ms.signer request >>= fun p =>
        pure (p.1, { ms with signer := p.2 }) := by
  simp [answerPlain]

theorem answerPlain_keeps (publicParam : PublicParam) (request : Tsig.Request C) (ms : MonitorState C)
    (s : FullState C) (hinv : Inv (ms, s))
    (hreq : ∀ i J leafIndex message parts, request ≠ .round2 i J leafIndex message parts) :
    ∀ y ∈ support ((simulateQ full ((answerPlain publicParam request).run ms)).run s),
      Keeps ms.signer y.1.2.signer y.2 := by
  intro y hy
  rw [answerPlain_run] at hy
  obtain ⟨w, hw, hy⟩ := mem_full_bind hy
  rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
  subst hy
  exact answerWith_keeps publicParam ms.signer s hinv.1 hinv.2 request hreq w hw

theorem answerMonitored_keeps (publicParam : PublicParam) (request : Tsig.Request C) (ms : MonitorState C)
    (s : FullState C) (hinv : Inv (ms, s)) :
    ∀ y ∈ support ((simulateQ full ((answerMonitored publicParam request).run ms)).run s),
      Keeps ms.signer y.1.2.signer y.2 := by
  cases request with
  | corrupt i => exact answerPlain_keeps publicParam _ ms s hinv fun _ _ _ _ _ h => by cases h
  | tree b => exact answerPlain_keeps publicParam _ ms s hinv fun _ _ _ _ _ h => by cases h
  | round1 i J leafIndex message => exact answerPlain_keeps publicParam _ ms s hinv fun _ _ _ _ _ h => by cases h
  | round2 i J leafIndex message parts => exact answerMonitored_round2_keeps publicParam i J leafIndex message parts ms s hinv

theorem checkOracle_run (dealer : Dealer C) (forgery : Tsig.Forgery) (ms : MonitorState C) :
    (checkOracle dealer forgery).run ms =
      (monadLift (checkStep dealer forgery ms.log) : MonitorM C Bool).run ms := by
  rw [checkOracle, StateT.run_bind, StateT.run_get, pure_bind]

theorem check_step (publicParam : PublicParam) (dealer : Dealer C) (forgery : Tsig.Forgery)
    (P : JointState C → Prop) (hP : ∀ ms s s', P (ms, s) → Extends (tableOf s) (tableOf s') → P (ms, s')) :
    StateT.PreservesInv (flat (monImpl publicParam dealer) (.inr forgery)) P := by
  rintro ⟨ms, s⟩ hinv z hz
  rw [flat_apply_run, support_map] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  rw [monImpl, QueryImpl.add_apply_inr, checkOracle_run] at hy
  obtain ⟨hms, hext⟩ := lift_keeps _ ms s y hy
  change P (y.1.2, y.2)
  rw [hms]
  exact hP ms s y.2 hinv hext

theorem Keeps.inv {ms ms' : MonitorState C} {s' : FullState C} (hseeds : ms.signer.dealer.seeds = valueSeeds C)
    (h : Keeps ms.signer ms'.signer s') : Inv (ms', s') :=
  ⟨by rw [h.1]; exact hseeds, h.2⟩

/-- The run with the monitor keeps its invariant. -/
theorem preserves_inv (publicParam : PublicParam) (dealer : Dealer C) :
    QueryImpl.PreservesInv (flat (monImpl publicParam dealer)) Inv := by
  rintro ((q | request) | forgery) ⟨ms, s⟩ hinv z hz
  · rw [flat_apply_run, support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    obtain ⟨hms, hext⟩ := lift_keeps (liftM ((DistinguisherSpec C).query (.inl q))) ms s y hy
    exact Keeps.inv hinv.1 (ms' := y.1.2) ⟨by rw [hms], by rw [hms]; exact hinv.2.mono hext⟩
  · rw [flat_apply_run, support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    change y ∈ support ((simulateQ full ((operatorMonitored publicParam request).run ms)).run s) at hy
    by_cases hstop : ms.stop = none
    · rw [operatorMonitored_run _ _ _ hstop] at hy
      obtain ⟨w, hw, hy⟩ := mem_full_bind hy
      rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
      subst hy
      exact Keeps.inv hinv.1 (answerMonitored_keeps publicParam request ms s hinv w hw)
    · have hsome : ms.stop.isSome = true := Option.ne_none_iff_isSome.mp hstop
      simp only [operatorMonitored, hsome, StateT.run_bind, StateT.run_get, pure_bind, ite_true, StateT.run_pure,
        StateT.run_modify, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hy
      subst hy
      exact hinv
  · exact check_step publicParam dealer forgery Inv (fun _ _ _ h hext => ⟨h.1, h.2.mono hext⟩) _ hinv z hz

/-- The run with the monitor keeps a stop. -/
theorem preserves_bad (publicParam : PublicParam) (dealer : Dealer C) :
    QueryImpl.PreservesInv (flat (monImpl publicParam dealer)) Bad := by
  rintro ((q | request) | forgery) ⟨ms, s⟩ hbad z hz
  · rw [flat_apply_run, support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    obtain ⟨hms, -⟩ := lift_keeps (liftM ((DistinguisherSpec C).query (.inl q))) ms s y hy
    change y.1.2.stop.isSome = true
    rw [hms]
    exact hbad
  · rw [flat_apply_run, support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    change y ∈ support ((simulateQ full ((operatorMonitored publicParam request).run ms)).run s) at hy
    have hsome : ms.stop.isSome = true := hbad
    simp only [operatorMonitored, hsome, StateT.run_bind, StateT.run_get, pure_bind, ite_true, StateT.run_pure,
      StateT.run_modify, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact hbad
  · exact check_step publicParam dealer forgery Bad (fun _ _ _ h _ => h) _ hbad z hz

end ThresholdLeanXmss.Reduction.MonitorErasureProof
