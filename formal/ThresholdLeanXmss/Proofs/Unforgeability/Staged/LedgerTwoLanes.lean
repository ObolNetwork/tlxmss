module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.LedgerInvariant
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.LedgerLanes
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.EndpointClassifyStructural

/-!
# Proofs: the two lanes of a signature win with the ledger of its run

Each signature win of the instrumented prepared run is in one of the two lanes, with the ledger of
the same run. That ledger has its prefix invariant at the final cache.
-/

@[expose] public section

open OracleComp OracleSpec

namespace LeanXmssStaged.CappedChain

open XmssSecurity (Concrete.CacheView.encodingHash Concrete.CacheView.topEncodingHash HashSpec
    SigningCacheTrace TargetSum.decodeDigest topKeyOf)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability

/-- Each signature win of the instrumented prepared run is in one of the two lanes, with the
ledger of the run, at its two decodes. The ledger has `ledgerPrefix` at the final cache. -/
theorem twoLanes_ledgerPreparedRun {j : StartLaw} (hj : Starts j)
    (a : SufCma.Adversary HashSpec RequestA Xmss.Message PublicKeyA AnswerA)
    (z : (Outcome × View) × SigningCacheTrace)
    (hz : z ∈ support (ledgerPreparedRun j a.main (SufCma.checkForgery schemeEager)))
    (s : Xmss.Signature) (hwin : z.1.1.1.2.2 = true)
    (hsig : z.1.1.1.2.1.1.signature = .signature s) :
    ledgerPrefix z.1.1.1.2.1.2 z.2 z.1.1.2 ∧
      let e := toLeafIndex s.leafIndex
      let f := toSignature s
      let p := z.1.2.secretKey.parameter
      ∃ bot enc, TargetSum.decodeDigest (Concrete.CacheView.encodingHash z.1.1.2 p e
        (toMessage z.1.1.1.2.1.1.message, f.randomness)) = some bot ∧
        TargetSum.decodeDigest (Concrete.CacheView.topEncodingHash z.1.1.2 p (topKeyOf e)
          (forgedBottomRoot z.1.1.2 p e bot f, f.top.randomness)) = some enc ∧
        TwoLanes z.2 z.1.1 z.1.2 s bot enc := by
  have hprepared : z.1 ∈ support (preparedRun j a.main (SufCma.checkForgery schemeEager)) := by
    rw [← ledgerPreparedRun_erase, support_map]
    exact ⟨z, hz, rfl⟩
  have hv : z.1.2 ∈ support trajectoryProgrammedGlobalChainKeygen := by
    simp only [preparedRun, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hprepared
    obtain ⟨⟨x, v⟩, hx, r, -, hzv⟩ := hprepared
    rw [hzv, ← OracleComp.support_eq_of_evalDistEq hj.2.1, support_map]
    exact ⟨(x, v), hx, rfl⟩
  exact ⟨ledgerPrefix_ledgerPreparedRun hj _ _ z hz,
    twoLanes_of_classified z.2 z.1.1 z.1.2 hv s
      (classifiesPrepared_of_starts j hj a z.1 hprepared s hwin hsig)⟩

end LeanXmssStaged.CappedChain
