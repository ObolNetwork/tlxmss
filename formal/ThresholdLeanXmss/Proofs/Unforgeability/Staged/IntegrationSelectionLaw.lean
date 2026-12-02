module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationSelection
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.EndpointSearch
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.SeedLaneMatchRun
public import EthLib.Cryptography.Proofs.Xmss.Security.XmssSecurity.Proof.Bridge.Signer
public import
  EthLib.Cryptography.Proofs.Xmss.Security.XmssSecurity.Proof.Deterministic.TrialSampling

/-!
# Proofs: the selection law of a new binding

At a fresh base, the search of the signer selects its randomizer with the law of the binding of
the model. The answer of the random oracle at the fresh base input is a full word, and its low
128 bits are the base. So the base is uniform. The
trials of the search are at other inputs, so the write of the base changes none of their lookups.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace LeanXmssStaged.CappedChain

open XmssSecurity (Bridge.OnlyQueries Bridge.erases_findCodeword_bottom
    Bridge.halfOf_zero_ofOutput_randomizer Bridge.overlay Bridge.overlay_of_none
    Concrete.precomputedSignWithEncoding Concrete.signingRandomness HashInput HashOutput HashSpec
    OracleWorld Randomness SecretKey Seeded.evalDist_randomizer Seeded.liftM_tableSignFrom
    Seeded.tableSignFrom randomnessBits romImpl signingAttemptLimit)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability

/-- A trial of the bottom search is not at the base input of its key. -/
theorem trialInput_ne_baseInput (publicParam : Xmss.PublicParam) (e : Xmss.LeafIndex)
    (seed : Xmss.Digest) (msg : Array UInt64) (rho : Xmss.Randomizer) :
    Hash.Keccak.lanesBytes (Xmss.thInput publicParam (.msg .bottom e) msg ++ rho.toArray) ≠
      baseInput publicParam .bottom e seed msg := by
  intro h
  have happend : Xmss.thInput publicParam (.msg .bottom e) msg ++ rho.toArray =
      Xmss.thInput publicParam (.msg .bottom e) (msg ++ rho.toArray) := by
    simp only [Xmss.thInput_eq_append, Array.append_assoc]
  rw [happend] at h
  obtain ⟨-, haddress, -⟩ := Xmss.thInput_inj (Hash.Keccak.lanesBytes_injective h)
  cases haddress

open XmssSecurity.Seeded in
/-- For a fixed base, the bottom search selects the randomizer of the trials of the model. -/
theorem findCodeword_run_eq_tableSignFrom (secretKey : SecretKey) (e : Xmss.LeafIndex)
    (message : Xmss.Message) (base : Randomness) (c : QueryCache HashSpec) :
    (fun x => x.1.map fun f => toRandomness f.1) <$>
        (simulateQ randomOracle (Xmss.Internal.findCodeword queryH (ofParam secretKey.parameter)
          .bottom e message.toArray (ofRandomizer base) 0 Xmss.Constants.MAX_RANDOMIZER_TRIALS :
            OracleComp HashSpec _)).run c =ᵈ
      (fun x => x.1.map (·.randomness)) <$>
        (simulateQ randomOracle (tableSignFrom base secretKey (toLeafIndex e) (toMessage message)
          signingAttemptLimit 0 : OracleComp HashSpec _)).run c := by
  have h := Bridge.erases_findCodeword_bottom ∅ secretKey (toLeafIndex e) (toMessage message) base
    (fun o => pure (o.map fun f => toRandomness f.1)) (fun o => pure (o.map (·.randomness)))
    (.pure _) (fun rho enc => by
      simp only [Option.map_some, toRandomness_ofRandomizer,
        Concrete.precomputedSignWithEncoding]
      exact .pure _) signingAttemptLimit 0
  rw [ofLeafIndex_toLeafIndex, ofMessage_toMessage] at h
  have hrun := h.lift_hash.evalDist_run c (fun _ _ h => by simp at h)
  change (simulateQ HashSpec.romImpl _).run c =ᵈ (simulateQ HashSpec.romImpl _).run c at hrun
  rw [run_romImpl_liftM, run_romImpl_liftM] at hrun
  simp only [bind_pure_comp, simulateQ_map, StateT.run_map] at hrun
  have hfst := hrun.map Prod.fst
  simp only [Functor.map_map] at hfst
  exact hfst

/-- The bottom search queries no base input of its key. -/
theorem findCodeword_onlyQueries_ne_base (publicParam : Xmss.PublicParam) (e : Xmss.LeafIndex)
    (seed : Xmss.Digest) (msg : Array UInt64) (base : Xmss.Randomizer) (trial fuel : ℕ) :
    Bridge.OnlyQueries (· ≠ baseInput publicParam .bottom e seed msg)
      (Xmss.Internal.findCodeword queryH publicParam .bottom e msg base trial fuel :
        OracleComp HashSpec _) := by
  simp only [Xmss.Internal.findCodeword]
  refine findFirst_onlyQueries _ _ (fun rho => ?_) _ _
  simp only [Xmss.hashTrials]
  exact ((queryH_onlyQueries (S := (· ≠ baseInput publicParam .bottom e seed msg)) _
    (trialInput_ne_baseInput publicParam e seed msg rho)).bind
    fun _ => .pure _).map _

/-- A computation that never queries `u` returns the same result from a cache with an entry at
`u`. -/
theorem fst_run_cacheQuery {α : Type} {oa : OracleComp HashSpec α} {u : HashInput}
    (h : Bridge.OnlyQueries (· ≠ u) oa) (c : QueryCache HashSpec) (y : HashOutput) :
    Prod.fst <$> (simulateQ randomOracle oa).run (c.cacheQuery u y) =
      Prod.fst <$> (simulateQ randomOracle oa).run c := by
  have hover : c.cacheQuery u y = Bridge.overlay ((∅ : QueryCache HashSpec).cacheQuery u y) c := by
    refine QueryCache.ext fun x => ?_
    by_cases hx : x = u
    · subst x
      simp [Bridge.overlay]
    · rw [QueryCache.cacheQuery_of_ne _ _ hx, Bridge.overlay_of_none
        (by rw [QueryCache.cacheQuery_of_ne _ _ hx]; rfl)]
  rw [hover, h.run_overlay (fun x hx => by rw [QueryCache.cacheQuery_of_ne _ _ hx]; rfl) c,
    Functor.map_map]

/-- A lifted hash computation runs in the random oracle model as in the random oracle. -/
theorem run_romImpl_liftM_hash {β : Type} (oa : OracleComp HashSpec β) (c : QueryCache HashSpec) :
    (simulateQ romImpl (liftM oa : OracleComp OracleWorld β)).run c =
      (simulateQ randomOracle oa).run c :=
  run_romImpl_liftM oa c

/-- The selection law of the actual binding step holds.

At a fresh base, the randomizer that the search selects has the law of the binding of the model.
The law is of `Option Randomness`, so it also holds for a failed search. The two outgoing caches
differ in general, because only the actual search writes the base. -/
theorem searchLawAtFreshBase : SearchLawAtFreshBase := by
  intro key secretKey c e message hparameter hfresh
  have hP : key.publicParam = ofParam secretKey.parameter := by
    rw [hparameter]
    exact (ofDigest_toDigest _).symm
  have hsample : (simulateQ romImpl (liftM Concrete.signingRandomness)).run c =
      (fun base => (base, c)) <$> Concrete.signingRandomness := by
    change (simulateQ (unifFwdImpl HashSpec +
        (randomOracle : QueryImpl HashSpec (StateT (QueryCache HashSpec) ProbComp)))
      (liftM Concrete.signingRandomness)).run c = _
    exact roSim.run_liftM (hashSpec := HashSpec)
      (randomOracle : QueryImpl HashSpec (StateT (QueryCache HashSpec) ProbComp))
      Concrete.signingRandomness c
  have hright : (fun z => z.1.result.map (·.randomness)) <$>
      (simulateQ romImpl (bindLeaf secretKey (toLeafIndex e) (toMessage message))).run c =
        (do
          let base ← Concrete.signingRandomness
          (fun x => x.1.map (·.randomness)) <$>
            (simulateQ randomOracle (Seeded.tableSignFrom base secretKey (toLeafIndex e)
              (toMessage message) signingAttemptLimit 0 : OracleComp HashSpec _)).run c) := by
    rw [bindLeaf, simulateQ_bind, StateT.run_bind, hsample, bind_map_left, map_bind]
    refine bind_congr fun base => ?_
    rw [← Seeded.liftM_tableSignFrom]
    simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
      run_romImpl_liftM_hash, map_bind, map_pure]
    rw [← bind_pure_comp]
  have hleft : (fun x => x.1.map fun f => toRandomness f.1) <$> searchRun key e message c = (do
          let y ← ($ᵗ HashOutput : ProbComp HashOutput)
          (fun x => x.1.map fun f => toRandomness f.1) <$>
            (simulateQ randomOracle (Xmss.Internal.findCodeword queryH
              (ofParam secretKey.parameter) .bottom e message.toArray
              (ofRandomizer (y.extractLsb' 0 randomnessBits)) 0
              Xmss.Constants.MAX_RANDOMIZER_TRIALS : OracleComp HashSpec _)).run c) := by
    rw [searchRun, run_romImpl_liftM, searchOfKey,
      show (Xmss.randomizerBase key.publicParam (key.prf queryH) .bottom e message.toArray :
        OracleComp HashSpec Xmss.Randomizer) = _ from randomizerBase_eq key .bottom e _]
    simp only [simulateQ_bind, HashSig.oracleHash, HasQuery.instOfMonadLift_query,
      simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query, id_map,
      StateT.run_bind, bind_map_left]
    rw [QueryImpl.withCaching_run_none _ hfresh, map_bind, bind_map_left]
    refine bind_congr fun y => ?_
    rw [show (Xmss.halfOf 0 (HashSig.ofOutputLanes y) : Xmss.Randomizer) =
        ofRandomizer (y.extractLsb' 0 randomnessBits) from
      Bridge.halfOf_zero_ofOutput_randomizer y]
    have h := congrArg (fun z => (fun o : Option Found => o.map fun f => toRandomness f.1) <$> z)
      (fst_run_cacheQuery (findCodeword_onlyQueries_ne_base key.publicParam e
        (key.seed .bottom e) message.toArray (ofRandomizer (y.extractLsb' 0 randomnessBits)) 0
            Xmss.Constants.MAX_RANDOMIZER_TRIALS) c y)
    simp only [Functor.map_map] at h
    rw [← hP]
    exact h
  rw [hright]
  refine (EvalDistEq.of_eq hleft).trans ((OracleComp.EvalDistEq.bind_congr_of_support _
    fun y _ => findCodeword_run_eq_tableSignFrom secretKey e message _ c).trans ?_)
  exact (EvalDistEq.of_eq (bind_map_left (fun y : HashOutput => y.extractLsb' 0 randomnessBits)
    ($ᵗ HashOutput) _).symm).trans (Seeded.evalDist_randomizer.bind_left fun base =>
      (fun x => x.1.map (·.randomness)) <$>
        (simulateQ randomOracle (Seeded.tableSignFrom base secretKey (toLeafIndex e)
          (toMessage message) signingAttemptLimit 0 : OracleComp HashSpec _)).run c)

end LeanXmssStaged.CappedChain
