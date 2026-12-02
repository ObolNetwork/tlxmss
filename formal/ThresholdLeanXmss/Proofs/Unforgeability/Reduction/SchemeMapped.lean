module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.MapMonad
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.Statements

/-!
# The scheme over the permutation is the mapped scheme (`SchemeIsMapped`)

`mapOracles_scheme` runs each query of the four fields of `Tsig.scheme` by a simulation that keeps
coins. The result is the scheme over the image of the hash, by the lemmas of `MapMonad.lean`.

`keccakImpl` sends the lane hash and the tagged-byte hash of `hashRom C` to Keccak-256 over the
permutation, as `Tsig.schemeRpm C` has them. The models are EthLib `schemeRpm_eq_mapOracles` and
`simulateQ_keccakImpl_queryLanes`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction

open OracleComp OracleSpec
open EthLib.Cryptography EthLib.Cryptography.Xmss
open EthLib.Cryptography.HashSig (HashSpec keccakImpl simulateQ_keccakImpl_liftM_prob
  simulateQ_keccakImpl_queryLanes)
open EthLib.Cryptography.Hash.Keccak (State digestEquiv keccak256With keccak256LanesWith)
open EthLib.Cryptography.LazyPermutation (PermSpec forward)
open EthLib.Base (listEquivByteArray)
open ThresholdLeanXmss.Tprf
open ThresholdLeanXmss.Reduction.MapMonad

variable {C : Committee}

namespace SchemeMapped

/-- A simulation that keeps coins sends the scheme over a hash to the scheme over the image of the
hash, in its four fields. -/
theorem mapOracles_scheme {ι κ : Type} {hs : OracleSpec ι} {hs' : OracleSpec κ}
    (hash : Tsig.Hash C (OracleComp (unifSpec + hs)))
    (impl : QueryImpl (unifSpec + hs) (OracleComp (unifSpec + hs')))
    (map_lift : ∀ {β : Type} (x : ProbComp β),
      simulateQ impl (liftM x : OracleComp (unifSpec + hs) β) = liftM x) :
    mapOracles (Tsig.scheme C hash) impl = Tsig.scheme C (mapHash (simulateQ impl) hash) := by
  have map_pure : ∀ {β : Type} (b : β), simulateQ impl (pure b : OracleComp (unifSpec + hs) β) = pure b :=
    fun b => simulateQ_pure impl b
  have map_bind : ∀ {β γ : Type} (x : OracleComp (unifSpec + hs) β) (f : β → OracleComp (unifSpec + hs) γ),
      simulateQ impl (x >>= f) = simulateQ impl x >>= fun b => simulateQ impl (f b) :=
    fun x f => simulateQ_bind impl x f
  simp only [mapOracles, Tsig.scheme, map_bind, map_pure,
    dealerKeyGen_map_monad (simulateQ impl) map_pure map_bind hash map_lift,
    answer_map_monad (simulateQ impl) map_pure map_bind hash,
    verifyWith_map_monad (simulateQ impl) map_pure map_bind hash.lanes,
    honestSignature_map_monad (simulateQ impl) map_pure map_bind hash]
  rfl

/-- A tagged-byte hash query run as Keccak-256 is Keccak-256 of the bytes over the permutation. -/
theorem simulateQ_keccakImpl_bytes (input : ByteArray) :
    simulateQ keccakImpl (digestEquiv <$> (liftM (HashSpec.query (listEquivByteArray.symm input)) :
      OracleComp (unifSpec + HashSpec) _)) = keccak256With forward input := by
  refine (simulateQ_map keccakImpl _ _).trans ?_
  change digestEquiv <$> simulateQ keccakImpl (liftM (OracleSpec.query (spec := unifSpec + HashSpec)
    (Sum.inr (listEquivByteArray.symm input)))) = _
  refine (congrArg (digestEquiv <$> ·) (simulateQ_spec_query keccakImpl _)).trans ?_
  change digestEquiv <$> (digestEquiv.symm <$>
    keccak256With forward (listEquivByteArray (listEquivByteArray.symm input))) = _
  rw [Equiv.apply_symm_apply, ← comp_map]
  exact (congrArg (· <$> keccak256With forward input)
    (funext digestEquiv.apply_symm_apply : _ = id)).trans (LawfulFunctor.id_map _)

/-- The hash calls of `hashRom C`, run as Keccak-256, are the hash calls of `Tsig.schemeRpm C`. -/
theorem mapHash_hashRom :
    mapHash (simulateQ keccakImpl) (hashRom C) =
      Tsig.Hash.ofBytes (keccak256LanesWith forward) (keccak256With forward) := by
  rw [hashRom, mapHash_ofBytes (simulateQ keccakImpl) (fun b => simulateQ_pure keccakImpl b)
    (fun x f => simulateQ_bind keccakImpl x f)]
  congr
  · exact funext simulateQ_keccakImpl_queryLanes
  · exact funext simulateQ_keccakImpl_bytes

end SchemeMapped

open SchemeMapped in
/-- The scheme over the permutation is the random-oracle scheme with each hash query run as
Keccak-256, in `keyGen`, `answer`, `verify` and `honest`. -/
theorem schemeIsMapped : SchemeIsMapped C := by
  unfold SchemeIsMapped schemeRom
  rw [mapOracles_scheme (hashRom C) keccakImpl fun x => simulateQ_keccakImpl_liftM_prob x, mapHash_hashRom]
  rfl

end ThresholdLeanXmss.Reduction
