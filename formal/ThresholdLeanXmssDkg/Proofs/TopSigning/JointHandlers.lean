module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.JointRun

/-!
# Agreement of the two forger handlers

Each query preserves the relation on outputs, operator states, binding flags and the log entries
that release operators.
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

variable (D : Coalition C) (top : GenTree) (pads : CellPadIndex C → Digest)

private theorem right_call (t : (unifSpec + HashSpec).Domain) (bad : Bool) :
    (rightImpl D (dealt f d D top pads) d.publicParam (.inl t)).run bad =
      (·, bad) <$> QueryImpl.ofLift (unifSpec + HashSpec) (Game C) t := by
  change simulateQ (outer C) ((StateT.lift _ : StateT Bool (ReductionM HashSpec C) _).run bad) = _
  simp [StateT.run_lift, outer, HasQuery.instOfMonadLift_query, map_eq_bind_pure_comp]

private theorem right_sign (data : Dealt C) (p : PublicParam) (q : Tsig.Request C)
    (h : ∀ bad, (topReductionImpl (Tsig.romHash C) D data p (.inr (.inl q))).run bad =
      (·, bad) <$> operatorQuery q) (bad : Bool) :
    (rightImpl D data p (.inr (.inl q))).run bad =
      (StateT.lift (Tsig.operatorOracle (Tsig.scheme C (Tsig.romHash C)) q) :
        StateT Bool (Game C) _).run bad := by
  change simulateQ (outer C) ((topReductionImpl _ D data p _).run bad) = _
  rw [h, simulateQ_map, outer_query]
  simp [StateT.run_lift]

private theorem right_top (q : TopRequest C) (bad : Bool) (r : Tsig.SignerState C) :
    run f (rightImpl D (dealt f d D top pads) d.publicParam (.inr (.inr q))) bad r =
      (fun a => (((a.1, bad || a.2), r), ([] : Log C))) <$>
        Fixed f (simulatedTopAnswer (Tsig.romHash C) D (dealt f d D top pads) d.publicParam q) := by
  unfold run
  change Fixed f (((simulateQ (outer C) (ReductionM.lift (simulatedTopAnswer (Tsig.romHash C) D (dealt f d D top pads) d.publicParam q) >>= fun x => pure (x.1, bad || x.2))).run r).run) = _
  simp [Fixed, simulateQ_bind, outer_lift, StateT.run_monadLift, map_eq_bind_pure_comp]

private theorem left_top (q : TopRequest C) (flags : Bool × Bool) (s : Tsig.SignerState C) :
    run f (leftImpl d D top pads (.inr (.inr q))) flags s =
      (fun w => (((w.1.1, flags.1, flags.2 || w.1.2), w.2), ([] : Log C))) <$>
        Fixed f (rowsAnswer D top pads s q) := by
  simp [run, Fixed, leftImpl, flagImpl, map_eq_bind_pure_comp]

private theorem fixed_operator (s : Tsig.SignerState C) (q : Tsig.Request C) :
    Fixed f (((Tsig.operatorOracle (Tsig.scheme C (Tsig.romHash C)) q).run s).run) =
      pure (let z := (Tsig.answer (Tsig.tableHash C f) s q).run
        (z, ([⟨q, z.1⟩] : Log C))) := by
  simp only [Fixed, Tsig.operatorOracle, StateT.run_mk, WriterT.run_mk, Tsig.scheme, simulateQ_map,
    fixed_answer, map_pure]

private theorem forward (q : Tsig.Request C)
    (h₁ : staticOperators (Tsig.romHash C) q = Tsig.operatorOracle (Tsig.scheme C (Tsig.romHash C)) q)
    (h₂ : ∀ bad, (topReductionImpl (Tsig.romHash C) D (dealt f d D top pads) d.publicParam (.inr (.inl q))).run bad =
      (·, bad) <$> operatorQuery q) :
    Steps f d (leftImpl d D top pads (.inr (.inl q)))
      (rightImpl D (dealt f d D top pads) d.publicParam (.inr (.inl q))) := by
  intro s r h hit bad β kl kr hk
  simp only [run, leftImpl, flagImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
    h₁, right_sign D _ _ q h₂, run_lift_layers, Fixed, simulateQ_map, fixed_operator, map_pure, pure_bind]
  simp only [fixed_operator f s q, map_pure, pure_bind]
  obtain ⟨hv, hs⟩ := answer_agree f d s r h q
  apply hk
  exact ⟨hv, rfl, hs, by dsimp only; rw [hv]⟩

/-- Every query in the forger interface preserves the joint observations. -/
theorem handlers (q : (ForgerSpec C).Domain) :
    Steps f d (leftImpl d D top pads q) (rightImpl D (dealt f d D top pads) d.publicParam q) := by
  rcases q with t | request | request
  · intro s r h hit bad β kl kr hk
    simp only [run, leftImpl, flagImpl, QueryImpl.add_apply_inl, StateT.run_mk,
      right_call, StateT.run_map, WriterT.run_map', Fixed, simulateQ_map, bind_map_left]
    have liftRun (u : Tsig.SignerState C) : ((QueryImpl.ofLift (unifSpec + HashSpec) (Game C) t).run u).run =
        (fun a => ((a, u), ([] : Log C))) <$> (liftM ((unifSpec + HashSpec).query t) : OracleComp (unifSpec + HashSpec) _) := by
      simp [QueryImpl.ofLift, WriterT.run]
      rfl
    simp only [liftRun, simulateQ_map, bind_map_left]
    exact bind_congr fun a => hk _ _ ⟨rfl, rfl, h, rfl⟩
  · cases request with
    | corrupt i =>
      intro s r h hit bad β kl kr hk
      change (run f (StateT.lift (pure none : Game C _)) (hit, bad) s >>= kl) = _
      have hr : (rightImpl D (dealt f d D top pads) d.publicParam (.inr (.inl (.corrupt i)))).run bad =
          pure (none, bad) := simulateQ_pure (outer C) _
      simp only [run, hr, run_lift_layers, Fixed, StateT.run_pure, WriterT.run_pure',
        simulateQ_pure, map_pure]
      exact hk _ _ ⟨rfl, rfl, h, rfl⟩
    | tree b =>
      intro s r h hit bad β kl kr hk
      have hr : (rightImpl D (dealt f d D top pads) d.publicParam (.inr (.inl (.tree b)))).run bad =
          pure (bottom f d b, bad) := simulateQ_pure (outer C) _
      change (run f (StateT.lift (Tsig.operatorOracle (Tsig.scheme C (Tsig.romHash C)) (.tree b)))
        (hit, bad) s >>= kl) = _
      simp only [run, hr, run_lift_layers, Fixed, simulateQ_map, Tsig.operatorOracle, Tsig.scheme,
        StateT.run_mk, WriterT.run_mk, fixed_tree f d s h.left b]
      exact hk _ _ ⟨rfl, rfl, ⟨stored_remember f d h.left b, h.right, h.corrupt, h.bound⟩, rfl⟩
    | round1 i J e m =>
      apply forward f d D top pads _ rfl
      intro bad
      simp [topReductionImpl, StateT.run_lift]
    | round2 i J e m parts =>
      apply forward f d D top pads _ rfl
      intro bad
      simp [topReductionImpl, StateT.run_lift]
  · intro s r h hit bad β kl kr hk
    rw [left_top, right_top, fixed_top f d D top pads s h.left, Functor.map_map,
      bind_map_left, bind_map_left]
    refine bind_congr fun a => hk _ _ ?_
    obtain ⟨hs, hc, hb⟩ := afterTop_fields f d D s h.left request
    exact ⟨rfl, rfl, ⟨hs, h.right, hc.trans h.corrupt, hb.trans h.bound⟩, rfl⟩

end ThresholdLeanXmss.Dkg.TreeGeneration.JointDistribution
