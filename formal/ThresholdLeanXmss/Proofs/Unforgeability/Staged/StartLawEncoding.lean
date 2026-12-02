module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationLedgerCount
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.StartLaw

/-!
# Proofs: the warm cache has no bottom encoding input

The warm cache has the entries of the view, the commitment inputs and the top base inputs.
A commitment input and a top base input are at no address of the model key generation.
So none of these entries is a bottom encoding input.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec

namespace LeanXmssStaged.CappedChain

open XmssSecurity (AtHashAddress Concrete.CacheView.encodingInput
    Concrete.honestKeygen_queryBound_zero_encodingAddress HashInput HashSpec LeafIndex Message
    PublicParameter Randomness TweakFields.tag atHashAddress_tweakableHashInput_iff bytesLE
    exists_encodingInput_of_encodingInputLeafIndex?_eq_some fieldBytes fieldBytes_injective
    hashDomainFields hashDomainFields_tag hashDomainTag tweakFields)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability

/-- A computation with no query in a set reads no input of that set. -/
theorem ReplayWithin.of_queryBound_zero {α : Type} (c : QueryCache HashSpec)
    (comp : OracleComp HashSpec α) (p : HashInput → Prop) {decide : DecidablePred p}
    (h : comp.IsQueryBoundP p 0) :
    ReplayWithin c comp (fun y => ¬ p y) := by
  induction comp using OracleComp.inductionOn with
  | pure a => exact ReplayWithin.pure a
  | query_bind x next ih =>
      rw [isQueryBoundP_query_bind_iff] at h
      have hx : ¬ p x := fun hp => by simpa [hp] using h.1
      intro s y hy
      rw [show (liftM (HashSpec.query x) >>= next : OracleComp HashSpec α) =
          liftM (HashSpec.query x) >>= next from rfl, replay_query_run] at hy
      rcases ih _ (by simpa [hx] using h.2 _) _ y hy with hs | hs
      · by_cases hyx : y = x
        · exact Or.inr (hyx ▸ hx)
        · rw [QueryCache.cacheQuery_of_ne _ _ hyx] at hs
          exact Or.inl hs
      · exact Or.inr hs

-- The computation stays a variable here, so the kernel never runs a replay.
/-- A replay of a computation with no query in a set has no entry in that set. -/
theorem replayRun_none_of_queryBound_zero {α : Type} (c : QueryCache HashSpec)
    (comp : OracleComp HashSpec α) (p : HashInput → Prop) {decide : DecidablePred p}
    (h : comp.IsQueryBoundP p 0) (y : HashInput) (hy : p y) : (replayRun c comp).2 y = none := by
  by_contra hne
  exact ((ReplayWithin.of_queryBound_zero c comp p h ∅ y hne).resolve_left fun h0 => h0 rfl) hy

/-- The replay of the model key generation reads no bottom encoding input. -/
theorem replayKeygen_encoding_none (key : IdealKey) (c : QueryCache HashSpec) (e : LeafIndex)
    (input : Message × Randomness) :
    (replayRun c (replayKeygen key c)).2
      (Concrete.CacheView.encodingInput (idealParameter key) e input) = none := by
  have hbound : (replayKeygen key c).IsQueryBoundP
      (AtHashAddress (idealParameter key) (.encoding e)) 0 :=
    Concrete.honestKeygen_queryBound_zero_encodingAddress (idealParameter key) (idealSecret key)
      (idealTopSecret key) (replayTopBase key c) e
  exact replayRun_none_of_queryBound_zero c (replayKeygen key c) _ hbound _
    ((atHashAddress_tweakableHashInput_iff (idealParameter key) _ _ _).2 rfl)

/-! ## The address of a commitment -/

/-- The address of a commitment has the bytes of type 7 and step 1. -/
theorem lanesBytes_commitmentAddress (e : UInt32) :
    Hash.Keccak.lanesBytes (commitmentAddress e).toArray =
      fieldBytes (tweakFields 7 1 (Xmss.layerHi .bottom 0).val e.toNat) := by
  have hlo : e.toNat < 2 ^ 32 := e.toNat_lt_size
  have hhi := (Xmss.layerHi .bottom 0).isLt
  have hbytes : (commitmentAddress e).bytes.toList =
      (EthLib.Base.ByteOrder.toLE 4 e.toNat).toList
        ++ (EthLib.Base.ByteOrder.toLE 3 (Xmss.layerHi .bottom 0).val).toList
        ++ (EthLib.Base.ByteOrder.toLE 1 (7 + 32 * 1)).toList
        ++ (EthLib.Base.ByteOrder.toLE 8 0).toList := by
    rw [Hash.Keccak.Lanes2.bytes_eq_toLE, Hash.Keccak.Lanes2.toNat, toNat_commitmentAddress_lo,
      show (commitmentAddress e).hi.toNat = 0 from rfl]
    generalize e.toNat = a at *
    generalize (Xmss.layerHi .bottom 0).val = b at *
    apply List.ext_getElem (by simp)
    intro j h1 h2
    simp only [Vector.length_toList] at h1
    apply UInt8.toNat_inj.mp
    simp only [Vector.getElem_toList, EthLib.Base.ByteOrder.toLE_eq_div, Vector.getElem_ofFn]
    interval_cases j <;> simp [UInt8.toNat_ofNat'] <;> omega
  rw [Hash.Keccak.lanesBytes_lanes2, hbytes]
  simp only [HashSig.toList_toLE, fieldBytes, tweakFields,
    HashSig.append_ofNat 7 1 (by norm_num) (by norm_num)]
  rfl

/-- A commitment input is `P`, an address of type 7, then the seed. -/
theorem commitmentInput_eq (parameter : PublicParameter) (e : UInt32) (seed : Xmss.Digest) :
    commitmentInput (ofParam parameter) e seed = bytesLE 16 parameter ++
      fieldBytes (tweakFields 7 1 (Xmss.layerHi .bottom 0).val e.toNat) ++
        Hash.Keccak.lanesBytes #[seed.lo, seed.hi, 0, 0] := by
  have harray : (#[(ofParam parameter).lo, (ofParam parameter).hi, (commitmentAddress e).lo,
      (commitmentAddress e).hi, seed.lo, seed.hi, 0, 0] : Array UInt64) =
      (ofParam parameter).toArray ++ (commitmentAddress e).toArray ++
        #[seed.lo, seed.hi, 0, 0] := rfl
  rw [commitmentInput, harray, Hash.Keccak.lanesBytes_append, Hash.Keccak.lanesBytes_append,
    toList_ofParam, lanesBytes_commitmentAddress]

/-- An input at an address of type 7 is at no address of the model. -/
theorem not_keygenAddressed_typeSeven (parameter : PublicParameter) (step hi lo : Nat)
    (payload : HashInput) :
    ¬ KeygenAddressedHashInput parameter
      (bytesLE 16 parameter ++ fieldBytes (tweakFields 7 step hi lo) ++ payload) := by
  rintro ⟨domain, htake, -⟩
  rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)] at htake
  have hfields : tweakFields 7 step hi lo = hashDomainFields domain :=
    fieldBytes_injective (List.append_right_injective _ htake)
  have htag := congrArg TweakFields.tag hfields
  have hseven : (tweakFields 7 step hi lo).tag = 7 := rfl
  rw [hashDomainFields_tag, hseven] at htag
  cases domain <;> simp only [hashDomainTag] at htag <;> exact absurd htag (by decide)

/-- An input of the warm cache outside the model key generation is at no address of the model. -/
theorem not_keygenAddressed_warmExtra (key : IdealKey) (c : QueryCache HashSpec) {y : HashInput}
    (h : WarmExtra key c y) : ¬ KeygenAddressedHashInput (idealParameter key) y := by
  rcases h with ⟨e, rfl⟩ | ⟨b, rfl⟩
  · rw [← ofParam_idealParameter key, commitmentInput_eq]
    exact not_keygenAddressed_typeSeven _ _ _ _ _
  · exact not_keygenAddressed_topBase key ⟨b, _, rfl⟩

/-- Neither family of extra warm inputs contains a bottom encoding input. -/
theorem not_warmExtra_encodingInput (key : IdealKey) (c : QueryCache HashSpec) (index : LeafIndex)
    (input : Message × Randomness) :
    ¬ WarmExtra key c (Concrete.CacheView.encodingInput (idealParameter key) index input) :=
  fun h => not_keygenAddressed_warmExtra key c h
    ⟨.encoding index, (atHashAddress_tweakableHashInput_iff _ _ _ _).2 rfl⟩

/-- The warm cache of a run of `WarmKeys` has no bottom encoding input. -/
theorem warmKeys_encoding_none (x : Input)
    (hx : x ∈ support ((simulateQ HashSpec.romImpl WarmKeys).run ∅)) (e : LeafIndex)
    (input : Message × Randomness) :
    x.2 (Concrete.CacheView.encodingInput (idealParameter x.1.2.key) e input) = none := by
  by_contra hne
  rcases warmCache_entries x hx _ hne with h | h
  · exact h (replayKeygen_encoding_none x.1.2.key x.2 e input)
  · exact not_warmExtra_encodingInput x.1.2.key x.2 e input h

-- The replay stays a variable here, so the kernel never runs it.
/-- The parameter of the view of a start is the parameter of its ideal key. -/
theorem viewOf_parameter (x : Input) :
    (viewOf x).secretKey.parameter = idealParameter x.1.2.key := by
  simp only [viewOf_eq]
  generalize replayRun x.2 (replayKeygen x.1.2.key x.2) = r
  rfl

/-- The warm cache of each start of the start law has no bottom encoding input. -/
theorem encodingFreeStart_startLaw : EncodingFreeStart startLaw := by
  intro z hz u e hu
  unfold startLaw at hz
  rw [support_map] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  rw [show (x, viewOf x).2.secretKey.parameter = idealParameter x.1.2.key from
    viewOf_parameter x] at hu
  obtain ⟨input, rfl⟩ := exists_encodingInput_of_encodingInputLeafIndex?_eq_some _ _ _ hu
  exact warmKeys_encoding_none x hx e input

end LeanXmssStaged.CappedChain
