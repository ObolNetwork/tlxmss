module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.RealHidden

/-!
# Coalition corruption in the game with top sessions

Starting from an empty coalition, corruption returns the dealer keys of the requested operators.
The game can pass these keys directly to its continuation.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal
open EthLib.Cryptography.SufCma (runIn)

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee}

/-- The corruption of the operators of a list in the coalition answers the keys of the dealer of
the state at each operator of the coalition and nothing at each other operator. -/
private theorem corrupt_mapM_output {ι : Type} {hs : OracleSpec ι}
    (H : Tsig.Hash C (OracleComp (unifSpec + hs))) (D : Coalition C) :
    ∀ (l : List C.Party) (st : Tsig.SignerState C), st.corrupt ⊆ D.1 →
      ∀ z ∈ support (((l.mapM fun i => if i ∈ D.1 then
          Tsig.operatorOracle (Tsig.scheme C H) (.corrupt i) else
          (pure none : GameM hs C (Option (Tsig.Keys C)))).run st).run),
        z.1.1 = l.map fun i => if i ∈ D.1 then some (st.dealer.keys i) else none
  | [], st, _, z, hz => by
    simp only [List.mapM_nil, StateT.run_pure, WriterT.run_pure', support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    rfl
  | i :: l, st, hsub, z, hz => by
    rw [List.mapM_cons, StateT.run_bind, WriterT.run_bind'] at hz
    obtain ⟨p, hp, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
    have hstep : p.1.1 = (if i ∈ D.1 then some (st.dealer.keys i) else none) ∧
        p.1.2 = { st with corrupt := if i ∈ D.1 then insert i st.corrupt else st.corrupt } := by
      by_cases hi : i ∈ D.1
      · have hcard : ¬ C.t - 1 < (insert i st.corrupt).card :=
          not_lt.2 ((Finset.card_le_card (Finset.insert_subset hi hsub)).trans D.2)
        simp only [hi, ↓reduceIte, Tsig.operatorOracle, Tsig.scheme, StateT.run, WriterT.run,
          StateT.mk, WriterT.mk, Tsig.answer, hcard, map_pure] at hp
        subst hp
        simp [hi]
      · simp only [hi, ↓reduceIte, StateT.run_pure, WriterT.run_pure', support_pure,
          Set.mem_singleton_iff] at hp
        subst hp
        simp [hi]
    have hsub' : p.1.2.corrupt ⊆ D.1 := by
      rw [hstep.2]
      dsimp only
      split_ifs with hi
      · exact Finset.insert_subset hi hsub
      · exact hsub
    simp only [support_map, Set.mem_image] at hz
    obtain ⟨q, hq, rfl⟩ := hz
    rw [StateT.run_bind, WriterT.run_bind'] at hq
    obtain ⟨r, hr, hq⟩ := (mem_support_bind_iff _ _ _).1 hq
    have hrest := corrupt_mapM_output H D l p.1.2 hsub' r hr
    simp only [StateT.run_pure, WriterT.run_pure', map_pure, support_pure,
      Set.mem_singleton_iff] at hq
    subst hq
    simp only [Prod.map, id, List.map_cons] at hrest ⊢
    rw [hrest, hstep.1, hstep.2]

/-- From a state with no corruption, the corruption answers the keys of the coalition under the
dealer of the state. -/
private theorem corruptCoalition_output {ι : Type} {hs : OracleSpec ι}
    (H : Tsig.Hash C (OracleComp (unifSpec + hs))) (D : Coalition C) (st : Tsig.SignerState C)
    (hst : st.corrupt = ∅) :
    ∀ z ∈ support (((corruptCoalition H D).run st).run), z.1.1 = coalitionKeys D st.dealer := by
  intro z hz
  unfold corruptCoalition at hz
  rw [StateT.run_bind, WriterT.run_bind'] at hz
  obtain ⟨p, hp, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
  have hout := corrupt_mapM_output H D C.parties st (by rw [hst]; exact Finset.empty_subset _) p hp
  simp only [StateT.run_pure, WriterT.run_pure', map_pure, support_pure,
    Set.mem_singleton_iff] at hz
  subst hz
  funext i
  simp only [Prod.map, id, hout, coalitionKeys, Committee.parties]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by simp only [List.length_finRange]; exact i.isLt)]
  simp

/-- Two continuations that agree on the support of the prefix give one `accepts`. -/
private theorem accepts_bind_eq_of_support {α : Type} (cache : HashSpec.QueryCache)
    (pre : OracleComp (unifSpec + HashSpec) α) (k₁ k₂ : α → OracleComp (unifSpec + HashSpec) Bool)
    (h : ∀ x ∈ support pre, k₁ x = k₂ x) :
    accepts cache (pre >>= k₁) = accepts cache (pre >>= k₂) := by
  unfold accepts
  rw [runIn_lazyFrom_bind, runIn_lazyFrom_bind, prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
  refine congrArg ENNReal.toReal (tsum_congr fun z => ?_)
  by_cases hz : z ∈ support ((simulateQ HashSpec.romImpl pre).run cache)
  · rw [h z.1 (mem_support_of_mem_support_simulateQ_run _ _ _ hz)]
  · have h0 : Pr{let y ← (simulateQ HashSpec.romImpl pre).run cache}[y = z] = 0 :=
      prEvent_eq_zero_of_forall_mem_support _ _ fun y hy (e : y = z) => hz (e ▸ hy)
    rw [h0, zero_mul, zero_mul]

/-- From a state with no corruption, a game that runs the corruption and a rest on its output
accepts as often as the game whose rest reads `coalitionKeys D st.dealer`. -/
theorem accepts_run_corruptCoalition_bind {α : Type} (cache : HashSpec.QueryCache)
    (H : Tsig.Hash C (OracleComp (unifSpec + HashSpec))) (D : Coalition C)
    (st : Tsig.SignerState C) (hst : st.corrupt = ∅)
    (k : (C.Party → Option (Tsig.Keys C)) → GameM HashSpec C α)
    (rest : (α × Tsig.SignerState C) × QueryLog (Tsig.OperatorSpec C) →
      OracleComp (unifSpec + HashSpec) Bool) :
    accepts cache ((((corruptCoalition H D >>= k).run st).run) >>= rest) =
      accepts cache ((((corruptCoalition H D >>= fun _ => k (coalitionKeys D st.dealer)).run st).run)
        >>= rest) := by
  rw [StateT.run_bind, WriterT.run_bind', StateT.run_bind, WriterT.run_bind', bind_assoc, bind_assoc]
  refine accepts_bind_eq_of_support cache _ _ _ fun p hp => ?_
  have ha := corruptCoalition_output H D st hst p hp
  obtain ⟨⟨a, st'⟩, w⟩ := p
  simp only at ha
  subst ha
  rfl

/-- `topForgeryGameTest` with the keys of the coalition under the dealer as the corruption output
that the forger gets. The corruption still runs for its state and its log. -/
def topForgeryGameKeys (test : ForgeryTest C) (D : Coalition C) (B : TopForger HashSpec C) :
    OracleComp (unifSpec + HashSpec) Bool := do
  let (out, st) ← (Tsig.scheme C (Tsig.romHash C)).keyGen
  let top ← dealerTree (Tsig.romHash C) st.dealer.publicParam st.dealer.seeds .top
  let topOperators : QueryImpl (TopSessionSpec C) (GameM HashSpec C) := fun request =>
    StateT.mk fun st => liftM (topAnswer (Tsig.romHash C) D top st request)
  let run : GameM HashSpec C Tsig.Forgery := do
    let _ ← corruptCoalition (Tsig.romHash C) D
    simulateQ (QueryImpl.ofLift (unifSpec + HashSpec) (GameM HashSpec C) +
        (staticOperators (Tsig.romHash C) + topOperators))
      (B.main ⟨out.publicKey, top, coalitionKeys D st.dealer⟩)
  let ((forgery, _), log) ← (run.run st).run
  test out st (forgery, log)

/-- The forger of `topForgeryGameTest` gets the keys of the coalition under the dealer. -/
theorem accepts_topForgeryGameTest_keys (cache : HashSpec.QueryCache) (test : ForgeryTest C)
    (D : Coalition C) (B : TopForger HashSpec C) :
    accepts cache (topForgeryGameTest test D B) = accepts cache (topForgeryGameKeys test D B) := by
  unfold topForgeryGameTest topForgeryGameKeys
  simp only [Tsig.scheme, bind_assoc, pure_bind]
  refine accepts_bind_eq_of_eq _ _ _ _ fun dealer cache => ?_
  refine accepts_bind_eq_of_eq _ _ _ _ fun top cache => ?_
  exact accepts_run_corruptCoalition_bind cache _ D _ rfl _ _

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing
