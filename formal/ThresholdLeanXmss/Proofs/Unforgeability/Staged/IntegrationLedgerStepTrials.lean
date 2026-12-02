module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.EndpointSearch
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.SeedLaneMatchRun

/-!
# Proofs: the trial loop of a new binding

The search of a binding queries its base and the encoding inputs of its own leaf index.
So it keeps each encoding lookup at another leaf index, also when no trial is accepted.
-/

@[expose] public section

open OracleComp OracleSpec

namespace LeanXmssStaged.CappedChain

open XmssSecurity (Bridge.OnlyQueries Bridge.OnlyQueries.bind Bridge.randomOracle_run_cache_eq
    Concrete.CacheView.encodingInput HashInput HashSpec LeafIndex Message OracleWorld
    PublicParameter Randomness atHashAddress_tweakableHashInput_iff encodingInputLeafIndex?
    encodingInputLeafIndex?_encodingInput exists_encodingInput_of_encodingInputLeafIndex?_eq_some)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability

/-- A computation that queries only inputs in `S` keeps the cache at each other input. -/
theorem onlyQueries_run_cache_eq {α : Type} {S : HashInput → Prop}
    {oa : OracleComp HashSpec α} (h : Bridge.OnlyQueries S oa) (pre : QueryCache HashSpec)
    (x : α × QueryCache HashSpec) (hx : x ∈ support ((simulateQ randomOracle oa).run pre))
    (u : HashInput) (hu : ¬ S u) : x.2 u = pre u := by
  induction h generalizing pre with
  | pure a =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
      rw [hx]
  | query y hy next _ ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
        mem_support_bind_iff] at hx
      obtain ⟨⟨o, mid⟩, hmid, hx⟩ := hx
      rw [ih o mid hx, Bridge.randomOracle_run_cache_eq y pre mid o hmid,
        QueryCache.cacheQuery_of_ne _ _ (by rintro rfl; exact hu hy)]

/-- An encoding input is at an address of the model key generation. -/
theorem keygenAddressed_encodingInput (p : PublicParameter) (e : LeafIndex)
    (y : Message × Randomness) :
    KeygenAddressedHashInput p (Concrete.CacheView.encodingInput p e y) :=
  ⟨.encoding e, (atHashAddress_tweakableHashInput_iff p _ _ _).2 rfl⟩

/-- The search of a binding queries only encoding inputs of its own leaf index, and inputs at
no leaf index. -/
theorem search_onlyQueries_ownLeaf (p : PublicParameter) (st : StateA) (e : Xmss.LeafIndex)
    (m : Xmss.Message) (hparam : toDigest st.key.publicParam = p) :
    Bridge.OnlyQueries (fun u => ∀ e', encodingInputLeafIndex? p u = some e' → e' = toLeafIndex e)
      (search Xmss.Unforgeability.H st e m) := by
  have hP : st.key.publicParam = ofParam p := by
    rw [← hparam]
    exact (ofDigest_toDigest _).symm
  simp only [search, Xmss.randomizerBase, IdealKey.prf, Xmss.Internal.findCodeword, hP]
  refine Bridge.OnlyQueries.bind ?_ fun base => findFirst_onlyQueries _ _ (fun rho => ?_) _ _
  · refine Bridge.OnlyQueries.bind (queryH_onlyQueries _ fun e' he' => ?_) fun _ => .pure _
    obtain ⟨y, hy⟩ := exists_encodingInput_of_encodingInputLeafIndex?_eq_some p _ e' he'
    rw [lanesBytes_thInput, toList_encode_rnd] at hy
    exact absurd (hy ▸ keygenAddressed_encodingInput p e' y) (not_keygenAddressed_rnd _ _ _ _)
  · simp only [Xmss.hashTrials]
    refine ((queryH_onlyQueries _ fun e' he' => ?_).bind fun _ => .pure _).map _
    have h := trialInput_eq p (toLeafIndex e) (toMessage m) (toRandomness rho)
    rw [ofLeafIndex_toLeafIndex, ofMessage_toMessage, ofRandomizer_toRandomness] at h
    rw [h, encodingInputLeafIndex?_encodingInput] at he'
    exact (Option.some.inj he').symm

/-- A search keeps each encoding lookup at another leaf index, also on exhaustion. -/
theorem search_otherLeaf (p : PublicParameter) (st : StateA) (e : Xmss.LeafIndex)
    (m : Xmss.Message) (hparam : toDigest st.key.publicParam = p) (pre : QueryCache HashSpec)
    (x : Option Found × QueryCache HashSpec)
    (hx : x ∈ support ((simulateQ HashSpec.romImpl
      (liftM (search Xmss.Unforgeability.H st e m) : OracleComp OracleWorld (Option Found))).run
        pre))
    (u : HashInput) (e' : LeafIndex) (hu : encodingInputLeafIndex? p u = some e')
    (hne : e' ≠ toLeafIndex e) : x.2 u = pre u := by
  rw [run_romImpl_liftM] at hx
  exact onlyQueries_run_cache_eq (search_onlyQueries_ownLeaf p st e m hparam) pre x hx u
    fun h => hne (h e' hu)

/-- The binding step keeps each encoding lookup at another leaf index, also on exhaustion.

It is the form of `search_otherLeaf` at the binding of the instrumented signer. -/
theorem bindWith_otherLeaf (p : PublicParameter) (st : StateE) (e : Xmss.LeafIndex)
    (m : Xmss.Message) (hparam : toDigest st.key.publicParam = p) (pre : QueryCache HashSpec)
    (x : StateE × QueryCache HashSpec)
    (hx : x ∈ support ((simulateQ HashSpec.romImpl
      (liftM (st.bindWith (search Xmss.Unforgeability.H) e m) : OracleComp OracleWorld StateE)).run
        pre))
    (u : HashInput) (e' : LeafIndex) (hu : encodingInputLeafIndex? p u = some e')
    (hne : e' ≠ toLeafIndex e) : x.2 u = pre u := by
  unfold StateE.bindWith at hx
  split_ifs at hx
  · simp only [liftM_pure, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hx
    rw [hx]
  · simp only [liftM_bind, liftM_pure, simulateQ_bind, simulateQ_pure, StateT.run_bind,
      StateT.run_pure, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact search_otherLeaf p st.toStateA e m hparam pre y hy u e' hu hne

end LeanXmssStaged.CappedChain
