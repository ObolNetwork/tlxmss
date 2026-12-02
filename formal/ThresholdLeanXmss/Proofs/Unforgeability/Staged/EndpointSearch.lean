module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.EndpointSteps
public import EthLib.Cryptography.Proofs.Xmss.Security.XmssSecurity.Proof.Bridge.Derivation
public import
  EthLib.Cryptography.Proofs.Xmss.Security.XmssSecurity.Proof.CappedChain.KeygenUnaddressedCache

/-!
# Proofs: the inputs of the search of a binding

The base of the search is at an address that the model key generation does not use.
Each trial of the search is an encoding input of the model.
So the search queries only inputs at which the source cache and the monitored cache agree.
-/

@[expose] public section

open OracleComp OracleSpec

namespace LeanXmssStaged.CappedChain

open XmssSecurity (Bridge.OnlyQueries Bridge.OnlyQueries.bind Concrete.CacheView.encodingInput
    Concrete.encodingPayload HashInput HashSpec LeafIndex Message PublicParameter Randomness
    TweakFields.tag bytesLE domainSuffix fieldBytes fieldBytes_injective hashDomainFields
    hashDomainFields_tag hashDomainTag tweakBytes tweakFields tweakableHashInput)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability

/-! ## The address of a randomizer base -/

/-- An input at the address of a randomizer base is at no address of the model. -/
theorem not_keygenAddressed_rnd (parameter : PublicParameter) (hi lo : Nat)
    (payload : HashInput) :
    ¬ KeygenAddressedHashInput parameter
      (bytesLE 16 parameter ++ fieldBytes (tweakFields 7 0 hi lo) ++ payload) := by
  rintro ⟨domain, htake, -⟩
  rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)] at htake
  have hfields : tweakFields 7 0 hi lo = hashDomainFields domain :=
    fieldBytes_injective (List.append_right_injective _ htake)
  have htag := congrArg TweakFields.tag hfields
  have hrnd : (tweakFields 7 0 hi lo).tag = 7 := rfl
  rw [hashDomainFields_tag, hrnd] at htag
  cases domain <;> simp only [hashDomainTag] at htag <;> exact absurd htag (by decide)

/-- The cache of a view of the model key generation has no input at the address of a randomizer
base. -/
theorem view_cache_rnd_eq_none (v : View)
    (hview : v ∈ support trajectoryProgrammedGlobalChainKeygen) (hi lo : Nat)
    (payload : HashInput) :
    v.cache (bytesLE 16 v.secretKey.parameter ++ fieldBytes (tweakFields 7 0 hi lo) ++ payload) =
      none :=
  Concrete.keygen_cache_none_unaddressed v.keyResult
    (trajectoryProgrammedGlobalChainKeygen_support_keyResult v hview) _
    (not_keygenAddressed_rnd _ _ _ _)

/-! ## The oracle inputs of the search -/

/-- The oracle input of a hash at an address and a payload. -/
theorem lanesBytes_thInput (parameter : PublicParameter) (address : Xmss.Address)
    (payload : Array UInt64) :
    Hash.Keccak.lanesBytes (Xmss.thInput (ofParam parameter) address payload) =
      bytesLE 16 parameter ++ Hash.Keccak.lanesBytes address.encode.toArray ++
        Hash.Keccak.lanesBytes payload := by
  rw [Xmss.thInput_eq_append, Hash.Keccak.lanesBytes_append, Hash.Keccak.lanesBytes_append,
    toList_ofParam]

/-- The oracle input of a trial of the bottom search is the encoding input of the model. -/
theorem trialInput_eq (parameter : PublicParameter) (idx : LeafIndex) (msg : Message)
    (r : Randomness) :
    Hash.Keccak.lanesBytes (Xmss.thInput (ofParam parameter) (.msg .bottom (ofLeafIndex idx))
        (ofMessage msg).toArray ++ (ofRandomizer r).toArray) =
      Concrete.CacheView.encodingInput parameter idx (msg, r) := by
  have happend : Xmss.thInput (ofParam parameter) (.msg .bottom (ofLeafIndex idx))
      (ofMessage msg).toArray ++ (ofRandomizer r).toArray =
      Xmss.thInput (ofParam parameter) (.msg .bottom (ofLeafIndex idx))
        ((ofMessage msg).toArray ++ (ofRandomizer r).toArray) := by
    simp only [Xmss.thInput_eq_append, Array.append_assoc]
  have haddress : Hash.Keccak.lanesBytes
      (Xmss.Address.msg .bottom (ofLeafIndex idx)).encode.toArray = tweakBytes (.encoding idx) := by
    rw [toList_encode_msg]
    exact fieldBytes_congr rfl rfl (by simp [Xmss.Layer.toNat]) (toNat_ofLeafIndex idx)
  have hpayload : Hash.Keccak.lanesBytes ((ofMessage msg).toArray ++ (ofRandomizer r).toArray) =
      Concrete.encodingPayload msg r ++ domainSuffix (.encoding idx) := by
    simp only [Hash.Keccak.lanesBytes_append, toList_ofMessage, toList_ofRandomizer]
    rfl
  rw [happend, lanesBytes_thInput, haddress, hpayload]
  simp only [Concrete.CacheView.encodingInput, tweakableHashInput, List.append_assoc]

/-- The oracle input of a trial of the bottom search is a comparable input. -/
theorem trialInput_comparable (parameter : PublicParameter) (e : Xmss.LeafIndex)
    (m : Xmss.Message) (rho : Xmss.Randomizer) :
    GlobalSigningComparableHashInput parameter
      (Hash.Keccak.lanesBytes
        (Xmss.thInput (ofParam parameter) (.msg .bottom e) m.toArray ++ rho.toArray)) := by
  have h := trialInput_eq parameter (toLeafIndex e) (toMessage m) (toRandomness rho)
  rw [ofLeafIndex_toLeafIndex, ofMessage_toMessage, ofRandomizer_toRandomness] at h
  exact ⟨_, _, _, h⟩

/-! ## The queries of the search -/

/-- A hash call queries its input. -/
theorem queryH_onlyQueries {S : HashInput → Prop} (x : Array UInt64)
    (h : S (Hash.Keccak.lanesBytes x)) :
    Bridge.OnlyQueries S (queryH x : OracleComp HashSpec Hash.Keccak.Lanes4) := by
  have hquery : (queryH x : OracleComp HashSpec Hash.Keccak.Lanes4) =
      liftM (HashSpec.query (Hash.Keccak.lanesBytes x)) >>= fun y => pure (ofOutput y) := by
    unfold queryH HashSig.queryLanes
    rw [map_eq_bind_pure_comp]
    rfl
  rw [hquery]
  exact .query _ h _ fun _ => .pure _

/-- A search of the first accepted trial queries only the inputs of its trials. -/
theorem findFirst_onlyQueries {S : HashInput → Prop} {κ β : Type} (trial : Nat → κ)
    (test : κ → OracleComp HashSpec (Option β)) (htest : ∀ k, Bridge.OnlyQueries S (test k)) :
    ∀ (fuel c : Nat), Bridge.OnlyQueries S (Wots.findFirst trial test c fuel)
  | 0, _ => .pure _
  | fuel + 1, c => by
      rw [Wots.findFirst]
      refine (htest (trial c)).bind fun r => ?_
      cases r with
      | some x => exact .pure _
      | none => exact findFirst_onlyQueries trial test htest fuel (c + 1)

/-- The search of a binding queries only comparable inputs and inputs that the view does not
have. -/
theorem search_onlyQueries (e : Xmss.LeafIndex) (m : Xmss.Message) (v : View) (st : StateA)
    (hview : v ∈ support trajectoryProgrammedGlobalChainKeygen)
    (hparam : toDigest st.key.publicParam = v.secretKey.parameter) :
    Bridge.OnlyQueries
      (fun u => GlobalSigningComparableHashInput v.secretKey.parameter u ∨ v.cache u = none)
      (search Xmss.Unforgeability.H st e m) := by
  have hP : st.key.publicParam = ofParam v.secretKey.parameter := by
    rw [← hparam]
    exact (ofDigest_toDigest _).symm
  simp only [search, Xmss.randomizerBase, IdealKey.prf, Xmss.Internal.findCodeword, hP]
  refine Bridge.OnlyQueries.bind ?_ fun base => findFirst_onlyQueries _ _ (fun rho => ?_) _ _
  · refine Bridge.OnlyQueries.bind (queryH_onlyQueries _ (Or.inr ?_)) fun _ => .pure _
    rw [lanesBytes_thInput, toList_encode_rnd]
    exact view_cache_rnd_eq_none v hview _ _ _
  · simp only [Xmss.hashTrials]
    exact ((queryH_onlyQueries _ (Or.inl (trialInput_comparable _ e m rho))).bind
      fun _ => .pure _).map _

end LeanXmssStaged.CappedChain
