module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Simulation.Relabel

/-!
# The flag games with the list of the hash calls of the forger

`flagCallRunOver` is the rest of a flag game after the key generation with the list of the hash
calls of the forger in the place of the hit flag.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec
open ThresholdLeanXmss.Reduction.MapMonad

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee}

section Over

variable {ι : Type} {hs : OracleSpec ι} (hash : Tsig.Hash C (OracleComp (unifSpec + hs)))
  (D : Coalition C) (forgerHash : QueryImpl (unifSpec + HashSpec) (OracleComp (unifSpec + hs)))

/-- The rest of `topFlagGameOver` after the key generation, with the list of the hash calls of the
forger in the place of the hit flag. It gives the win, the list and the binding flag. -/
def flagCallRunOver {α : Type} (makeTop : Tsig.Dealer C → OracleComp (unifSpec + hs) (GenTree × α))
    (answer : α → GenTree → Tsig.SignerState C → (request : TopRequest C) →
      OracleComp (unifSpec + hs) ((TopSessionSpec C request × Bool) × Tsig.SignerState C))
    (B : TopForger HashSpec C) (out : Tsig.PublicOutput) (st : Tsig.SignerState C) :
    OracleComp (unifSpec + hs) (Bool × List (unifSpec + HashSpec).Domain × Bool) := do
  let (top, values) ← makeTop st.dealer
  let run : CallOverM hs C Tsig.Forgery := do
    let coalition ← StateT.lift (corruptCoalition hash D)
    simulateQ (callImplOver hash forgerHash (answer values top)) (B.main ⟨out.publicKey, top, coalition⟩)
  let (((forgery, calls, bound), _), log) ← ((run.run ([], false)).run st).run
  let win ← Tsig.checkForgery (Tsig.scheme C hash) out st (forgery, log)
  pure (win, calls, bound)

/-- The flags of a flag game from the win, the list of the hash calls of the forger and the
binding flag, on the dealer `dealer`. -/
def callFlags (dealer : Tsig.Dealer C) (r : Bool × List (unifSpec + HashSpec).Domain × Bool) :
    Bool × Bool × Bool :=
  (r.1, decide (KeyCollision dealer) || decide (∃ t ∈ r.2.1, IsHiddenCall D dealer t), r.2.2)

/-- The hit flag of a flag game is the key collision or the event that one of the hash calls of the
forger is at a hidden input. -/
theorem topFlagRunOver_eq_map {α : Type}
    (makeTop : Tsig.Dealer C → OracleComp (unifSpec + hs) (GenTree × α))
    (answer : α → GenTree → Tsig.SignerState C → (request : TopRequest C) →
      OracleComp (unifSpec + hs) ((TopSessionSpec C request × Bool) × Tsig.SignerState C))
    (B : TopForger HashSpec C) (out : Tsig.PublicOutput) (st : Tsig.SignerState C) :
    topFlagRunOver hash D forgerHash makeTop answer B out st =
      callFlags D st.dealer <$> flagCallRunOver hash D forgerHash makeTop answer B out st := by
  unfold topFlagRunOver flagCallRunOver
  simp only [map_bind]
  refine bind_congr fun topValues => ?_
  obtain ⟨top, values⟩ := topValues
  dsimp only
  let flagImpl := flagImplOver hash D forgerHash st.dealer (answer values top)
  let listImpl := callImplOver hash forgerHash (answer values top)
  let f : List (unifSpec + HashSpec).Domain × Bool → Bool × Bool := fun s =>
    (decide (KeyCollision st.dealer) || decide (∃ t ∈ s.1, IsHiddenCall D st.dealer t), s.2)
  have hstep : ∀ t s, (flagImpl t).run (f s) = Prod.map id f <$> (listImpl t).run s := by
    rintro (t | (request | request)) s
    · simp only [flagImpl, listImpl, flagImplOver, callImplOver, f, QueryImpl.add_apply_inl,
        StateT.run_mk, Functor.map_map]
      congr 1
      funext a
      simp only [Prod.map, id, List.mem_cons, exists_eq_or_imp, Prod.mk.injEq, and_true]
      by_cases h : IsHiddenCall D st.dealer t <;> simp [h]
    · simp [flagImpl, listImpl, flagImplOver, callImplOver, f]
    · simp only [flagImpl, listImpl, flagImplOver, callImplOver, f, QueryImpl.add_apply_inr]
      refine StateT.ext fun st' => ?_
      simp only [StateT.run_map, StateT.run_mk, map_bind, map_pure]
      rfl
  have hrun : ∀ s, (do
        let coalition ← StateT.lift (corruptCoalition hash D)
        simulateQ flagImpl (B.main ⟨out.publicKey, top, coalition⟩) : FlagOverM hs C Tsig.Forgery).run
          (f s) =
      Prod.map id f <$> (do
        let coalition ← StateT.lift (corruptCoalition hash D)
        simulateQ listImpl (B.main ⟨out.publicKey, top, coalition⟩) : CallOverM hs C Tsig.Forgery).run
          s := by
    intro s
    simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, map_bind]
    exact bind_congr fun c => run_simulateQ_map_state listImpl flagImpl f hstep _ s
  have h0 := hrun ([], false)
  have hf0 : f ([], false) = (decide (KeyCollision st.dealer), false) := by simp [f]
  rw [hf0] at h0
  simp only [flagImpl, listImpl] at h0
  rw [h0]
  simp only [StateT.run_map, WriterT.run_map', bind_map_left, map_pure]
  refine bind_congr fun a => bind_congr fun _ => ?_
  rfl

end Over

section Map

variable {ι₁ ι₂ : Type} {hs₁ : OracleSpec ι₁} {hs₂ : OracleSpec ι₂}
  (impl : QueryImpl (unifSpec + hs₁) (OracleComp (unifSpec + hs₂)))
  (hash : Tsig.Hash C (OracleComp (unifSpec + hs₁))) (D : Coalition C)
  (forgerHash : QueryImpl (unifSpec + HashSpec) (OracleComp (unifSpec + hs₁)))

/-- A coin-preserving oracle simulation commutes with the forger run that records its byte
inputs. -/
theorem flagCallRunOver_map {α : Type}
    (makeTop : Tsig.Dealer C → OracleComp (unifSpec + hs₁) (GenTree × α))
    (answer : α → GenTree → Tsig.SignerState C → (request : TopRequest C) →
      OracleComp (unifSpec + hs₁) ((TopSessionSpec C request × Bool) × Tsig.SignerState C))
    (B : TopForger HashSpec C) (out : Tsig.PublicOutput) (st : Tsig.SignerState C) :
    simulateQ impl (flagCallRunOver hash D forgerHash makeTop answer B out st) =
      flagCallRunOver (Mpc.mapHash (simulateQ impl) hash) D (fun t => simulateQ impl (forgerHash t))
        (fun dealer => simulateQ impl (makeTop dealer))
        (fun values top st request => simulateQ impl (answer values top st request)) B out st := by
  unfold flagCallRunOver
  rw [simulateQ_bind]
  refine bind_congr fun topValues => ?_
  obtain ⟨top, values⟩ := topValues
  dsimp only
  rw [simulateQ_bind, ← run_layersHom, MonadHom.mmap_bind, layersHom_lift, corruptCoalition_map]
  have himpl : (fun t => layersHom _ _ _ impl (callImplOver hash forgerHash (answer values top) t)) =
      callImplOver (Mpc.mapHash (simulateQ impl) hash) (fun t => simulateQ impl (forgerHash t))
        (fun st request => simulateQ impl (answer values top st request)) :=
    funext fun t => callImplOver_map impl hash forgerHash _ t
  simp only [simulateQ_natural, himpl]
  refine bind_congr fun p => ?_
  rcases p with ⟨⟨⟨forgery, calls, bound⟩, st'⟩, log⟩
  simp only [simulateQ_bind, simulateQ_pure, checkForgery_map impl hash]

end Map

section Relabel

variable (σ : Seed → Seed) (hash : Tsig.Hash C (OracleComp (unifSpec + HashSpec))) (D : Coalition C)
  (forgerHash : QueryImpl (unifSpec + HashSpec) (OracleComp (unifSpec + HashSpec)))

/-- The run with the list of the hash calls of the forger on the state with the dealer after `σ`
is the run with the hash calls after `σ`, when `σ` fixes `zeroSeed` and the keys of the coalition,
and the top tree and the operators of the top sessions read the dealer the same way. -/
theorem flagCallRunOver_relabelSigner (hzero : σ zeroSeed = zeroSeed) {α : Type}
    (makeTop makeTop' : Tsig.Dealer C → OracleComp (unifSpec + HashSpec) (GenTree × α))
    (answer answer' : α → GenTree → Tsig.SignerState C → (request : TopRequest C) →
      OracleComp (unifSpec + HashSpec) ((TopSessionSpec C request × Bool) × Tsig.SignerState C))
    (hmake : ∀ dealer, makeTop (relabelDealer σ dealer) = makeTop' dealer)
    (hanswer : ∀ values top st request, answer values top (relabelSigner σ st) request =
      Prod.map id (relabelSigner σ) <$> answer' values top st request)
    (B : TopForger HashSpec C) (out : Tsig.PublicOutput) (st : Tsig.SignerState C)
    (hfix : ∀ i ∈ D.1, relabelKeys σ (st.dealer.keys i) = st.dealer.keys i) :
    flagCallRunOver hash D forgerHash makeTop answer B out (relabelSigner σ st) =
      flagCallRunOver (relabelTsig σ hash) D forgerHash makeTop' answer' B out st := by
  unfold flagCallRunOver
  rw [show (relabelSigner σ st).dealer = relabelDealer σ st.dealer from rfl, hmake]
  refine bind_congr fun topValues => ?_
  obtain ⟨top, values⟩ := topValues
  dsimp only
  let impl₁ := callImplOver (relabelTsig σ hash) forgerHash (answer' values top)
  let impl₂ := callImplOver hash forgerHash (answer values top)
  have hstep : ∀ t fl s, ((impl₂ t).run fl).run (relabelSigner σ s) =
      Prod.map id (relabelSigner σ) <$> ((impl₁ t).run fl).run s := by
    rintro (t | (request | request)) fl s
    · simp [impl₁, impl₂, callImplOver]
    · simp [impl₁, impl₂, callImplOver, StateT.run_lift,
        staticOperators_relabelSigner σ hash hzero]
    · simp [impl₁, impl₂, callImplOver, hanswer]
      refine WriterT.ext _ _ ?_
      simp only [WriterT.run_map', liftM, monadLift, MonadLift.monadLift, WriterT.run_mk,
        Functor.map_map]
      rfl
  have hkey : (((do
        let coalition ← StateT.lift (corruptCoalition hash D)
        simulateQ impl₂ (B.main ⟨out.publicKey, top, coalition⟩) : CallOverM HashSpec C Tsig.Forgery).run
          ([], false)).run (relabelSigner σ st)).run =
      (fun p => ((p.1.1, relabelSigner σ p.1.2), p.2)) <$> (((do
        let coalition ← StateT.lift (corruptCoalition (relabelTsig σ hash) D)
        simulateQ impl₁ (B.main ⟨out.publicKey, top, coalition⟩) : CallOverM HashSpec C Tsig.Forgery).run
          ([], false)).run st).run := by
    rw [corruptCoalition_relabelTsig]
    simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, WriterT.run_bind']
    rw [run_corruptCoalition_relabelSigner σ hash D hzero st hfix, bind_map_left]
    simp only [map_bind]
    refine bind_congr fun p => ?_
    rw [run_simulateQ_map_inner impl₁ impl₂ (relabelSigner σ) hstep]
    simp only [WriterT.run_map', Functor.map_map]
    rfl
  simp only [impl₁, impl₂] at hkey
  rw [hkey, bind_map_left]
  refine bind_congr fun p => ?_
  rw [checkForgery_relabelSigner]

end Relabel

end ThresholdLeanXmss.Dkg.TreeGeneration
