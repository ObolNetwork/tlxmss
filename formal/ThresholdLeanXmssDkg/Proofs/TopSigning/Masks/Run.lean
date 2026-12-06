module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Masks.Replay

/-! # Equality of two adaptive forger runs with locked roots -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace ThresholdLeanXmss.Dkg.TreeGeneration.TopMask

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec TopParts
attribute [local instance] Classical.propDecidable
attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

private theorem simulate_eq {κ : Type} {spec : OracleSpec.{0,0} κ} {F S W : Type}
    [EmptyCollection W] [Append W] [LawfulAppend W]
    (i j : QueryImpl spec (StateT F (StateT S (WriterT W (OracleComp Recorded)))))
    (inv : S → Prop)
    (step : ∀ t f s, inv s → (((i t).run f).run s).run = (((j t).run f).run s).run ∧
      ∀ z ∈ support (((i t).run f).run s).run, inv z.1.2)
    {α : Type} (oa : OracleComp spec α) :
    ∀ f s, inv s → (((simulateQ i oa).run f).run s).run = (((simulateQ j oa).run f).run s).run := by
  induction oa using OracleComp.inductionOn with
  | pure a => intros; rfl
  | query_bind t k ih =>
    intro f s hs
    rw [simulateQ_query_bind,simulateQ_query_bind]
    simp only [StateT.run_bind,WriterT.run_bind']
    change ((((i t).run f).run s).run >>= _) = ((((j t).run f).run s).run >>= _)
    rw [← (step t f s hs).1]
    apply bind_congr_of_forall_mem_support
    intro z hz
    rw [ih _ _ _ ((step t f s hs).2 z hz)]

variable {C : Committee} {D : Coalition C} {h k : Tsig.Hash C (OracleComp Recorded)}
  {d : Tsig.Dealer C} {root : Roots} (ag : Agree h k) (hb : Builds h d root)
  (fh : QueryImpl (unifSpec + HashSpec) (OracleComp Recorded)) (p q : Part C)
  (he : ∀ s, s.dealer = d → ∀ i J, i ∉ D.1 → i ∈ J.1 → ∀ b (t : Tsig.BottomTree),
    t.root = root b → ∀ c, p s i J b t (padPoint b c) = q s i J b t (padPoint b c))

include ag hb in
private theorem operator_step (st : Tsig.SignerState C) (hs : Locked d root st) (r : Tsig.Request C) :
    ((staticOperators h r).run st).run = ((staticOperators k r).run st).run ∧
    ∀ z ∈ support ((staticOperators h r).run st).run, Locked d root z.1.2 := by
  have hop : ∀ (H : Tsig.Hash C (OracleComp Recorded)) r, ((Tsig.operatorOracle (Tsig.scheme C H) r).run st).run =
      (fun result => (result, [⟨r,result.1⟩])) <$> Tsig.answer H st r := fun _ _ => rfl
  have keep := fun (r : Tsig.Request C) => @answer_locked C h d root hb st hs r
  cases r with
  | corrupt i =>
    refine ⟨rfl,fun z hz => ?_⟩
    change z ∈ support (pure _ : OracleComp Recorded _) at hz
    simp only [support_pure,Set.mem_singleton_iff] at hz
    subst z
    exact hs
  | _ =>
      simp only [staticOperators,hop,← ag.answer]
      refine ⟨trivial,fun z hz => ?_⟩
      rw [support_map] at hz
      obtain ⟨y,hy,rfl⟩ := hz
      exact keep _ hy

include ag hb he in
private theorem call_step (top : GenTree) :
    ∀ t f s, Locked d root s →
      (((callImplOver h fh (topFlagAnswerOver h D p (realTopSearch h) top) t).run f).run s).run =
        (((callImplOver k fh (topFlagAnswerOver k D q (realTopSearch k) top) t).run f).run s).run ∧
      ∀ z ∈ support (((callImplOver h fh (topFlagAnswerOver h D p (realTopSearch h) top) t).run f).run s).run,
        Locked d root z.1.2 := by
  rintro (t | r | r) f s hlock
  · simp [callImplOver,StateT.run_monadLift,hlock]
  · simp only [callImplOver,QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,run_lift_layers]
    obtain ⟨e,keep⟩ := operator_step ag hb s hlock r
    refine ⟨by rw [e],?_⟩
    rintro z hz
    rw [support_map] at hz
    obtain ⟨y,hy,rfl⟩ := hz
    exact keep y hy
  · have e : ∀ (H : Tsig.Hash C (OracleComp Recorded)) (P : Part C),
        (((callImplOver H fh (topFlagAnswerOver H D P (realTopSearch H) top) (.inr (.inr r))).run f).run s).run =
        (fun y => (((y.1.1, (f.1, f.2 || y.1.2)), y.2), ∅)) <$>
          topFlagAnswerOver H D P (realTopSearch H) top s r := by
        intros; simp [callImplOver]
    rw [e,e]
    constructor
    · rw [top_eq ag hb hlock p q he]
    · intro z hz
      rw [support_map] at hz
      obtain ⟨y,hy,rfl⟩ := hz
      exact top_locked hb hlock p top r hy

private theorem corrupt_eq : corruptCoalition k D = corruptCoalition h D := by
  rw [corruptCoalition_eq_mapM,corruptCoalition_eq_mapM]
  have e : corruptStep k D = corruptStep h D := by
    funext i
    apply StateT.ext
    intro st
    apply WriterT.ext
    by_cases hi : i ∈ D.1
    · rw [run_corruptStep_of_mem _ _ hi,run_corruptStep_of_mem _ _ hi]
    · rw [run_corruptStep_of_not_mem _ _ hi,run_corruptStep_of_not_mem _ _ hi]
  rw [e]

include ag hb he in
/-- Agreement on ordinary answers and parts at locked roots gives equal adaptive forger runs. -/
theorem run_eq {α : Type} (makeTop : Tsig.Dealer C → OracleComp Recorded (GenTree × α))
    (B : TopForger HashSpec C) (out : Tsig.PublicOutput) (st : Tsig.SignerState C) (hs : Locked d root st) :
    flagCallRunOver h D fh makeTop (fun _ => topFlagAnswerOver h D p (realTopSearch h)) B out st =
    flagCallRunOver k D fh makeTop (fun _ => topFlagAnswerOver k D q (realTopSearch k)) B out st := by
  have check : ∀ y, Tsig.checkForgery (Tsig.scheme C h) out st y = Tsig.checkForgery (Tsig.scheme C k) out st y := by
    obtain ⟨hl,hp,-⟩ := ag
    cases h; cases k
    dsimp only at hl hp
    subst hl hp
    intro; rfl
  unfold flagCallRunOver
  refine bind_congr fun ⟨top,values⟩ => ?_
  dsimp only
  simp only [check]
  apply congrArg (· >>= _)
  simp only [StateT.run_bind,WriterT.run_bind',run_lift_layers,bind_map_left]
  rw [corrupt_eq (k := k) (h := h) (D := D)]
  apply bind_congr_of_forall_mem_support
  intro y hy
  have H := corruptCoalition_trees h D st hy
  have lock : Locked d root y.1.2 := ⟨H.1.trans hs.1,fun b t ht => hs.2 b t (H.2 ▸ ht)⟩
  apply congrArg (_ <$> ·)
  exact simulate_eq _ _ (Locked d root) (call_step ag hb fh p q he top) _ _ _ lock

end ThresholdLeanXmss.Dkg.TreeGeneration.TopMask
