module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationLedger
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationProject
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.EndpointSteps
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.StartLaw

/-!
# Proofs: the first state of the right-hand program with the ledger

The first state of the right-hand program reveals the top ends. The reveals update
`causal.revealed` and keep the merged hash cache.
At a matched start this state is `startAt`, its public key is the key of the source, and its
reveals cost no hazard. The ledger starts empty.
-/

@[expose] public section

open OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational

namespace LeanXmssStaged.CappedChain

open XmssSecurity (ChainIndex Digest FirstLaneOracleSimulation.eagerTraceImpl HashSpec TopIndex
    chainEndpointDigit)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability

/-- The first state of the right-hand program, with the top ends of the table revealed. -/
noncomputable def rightInitialState (r : RightStart) (table : GlobalChainValueIndex → Digest) :
    RightState :=
  let s := globalFilteredCausalKeygenState r.view
  ⟨fun _ => none, fun _ => none, [], globalIndicesRevealResult table topEndIndices
    { s with cache := QueryCache.ofFn fun input => (s.cache input).orElse fun _ => r.side input }⟩

/-- The first state of the right-hand program is one state, with the trace of the reveals. -/
theorem simulate_eagerTrace_rightInitial (r : RightStart) (table : GlobalChainValueIndex → Digest) :
    (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table) (rightInitial r)).run =
      pure (rightInitialState r table,
        liftGlobalChainTrace (globalIndicesRevealTrace table topEndIndices)) := by
  have hfilter : ∀ s : GlobalCausalHashState, s.revealed = (fun _ => none) →
      topEndIndices.filter (fun index => (s.revealed index).isNone) = topEndIndices :=
    fun s hs => List.filter_eq_self.2 fun index _ => by simp [hs]
  rw [rightInitial, simulateQ_map, WriterT.run_map, simulate_eagerTrace_revealNew,
    hfilter _ rfl]
  rfl

/-- The merged cache of the right-hand program is the cache of `startAt`, by the two clauses
of the side cache. -/
theorem rightInitialState_monitored (z : Input × View) (r : RightStart)
    (table : GlobalChainValueIndex → Digest) (hmatch : StartMatches z r table) :
    (⟨(rightInitialState r table).causal,
        (liftGlobalChainTrace (globalIndicesRevealTrace table topEndIndices)).chainActions⟩ :
      GlobalMonitoredCausalState) = startAt z.2 ((r.view, table), r.edgeHigh) z.1.2 := by
  have htable : z.2.table = table := hmatch.1.1.1.1.1
  obtain ⟨-, -, -, -, -, hside, hcached⟩ := hmatch
  rw [liftGlobalChainTrace_chainActions, startAt, rightInitialState, htable]
  dsimp only
  congr 3
  refine congrArg QueryCache.ofFn (funext fun u => ?_)
  by_cases hu : z.2.cache u = none
  · simp [hu, hside u hu]
  · simp only [hu, Option.isNone_iff_eq_none, ite_false, hcached u hu]
    cases (globalFilteredCausalKeygenState r.view).cache u <;> rfl

/-- A start of `WarmKeys` has no kept search result. -/
theorem found_of_warmKeys (x : Input)
    (hx : x ∈ support ((simulateQ HashSpec.romImpl WarmKeys).run ∅)) :
    x.1.2.found = fun _ => none := by
  rw [warmKeys_run_eq] at hx
  simp only [mem_support_bind_iff, support_map, Set.mem_image] at hx
  obtain ⟨-, -, w, -, rfl⟩ := hx
  rfl

/-- Each end of a top chain is in `topEndIndices`. -/
theorem mem_topEndIndices (i : ChainIndex) (b : TopIndex) :
    ((i, .inr b, chainEndpointDigit) : GlobalChainValueIndex) ∈ topEndIndices := by
  unfold topEndIndices
  exact List.mem_map_of_mem (Finset.mem_toList.2 (Finset.mem_univ (i, b)))

/-- The public key of the right-hand program is the key of the source at a matched start. -/
theorem rightPublicKey_rightInitialState (z : Input × View) (r : RightStart)
    (table : GlobalChainValueIndex → Digest) (hmatch : StartMatches z r table)
    (hpublic : PublicStartMatches z.1.1.1 z.2) :
    rightPublicKey r (rightInitialState r table) = z.1.1.1 := by
  have htable : z.2.table = table := hmatch.1.1.1.1.1
  have hkey : z.2.publicKey = r.view.publicKey := hmatch.1.1.1.1.2.1
  subst htable
  obtain ⟨-, -, -, -, hcommitments, -, -⟩ := hmatch
  obtain ⟨hpk, hends⟩ := hpublic
  generalize z.1.1.1 = pk at hpk hends hcommitments ⊢
  obtain ⟨publicKey, ends, commitments⟩ := pk
  dsimp only at hpk hends hcommitments
  simp only [rightPublicKey, PublicKeyA.mk.injEq]
  refine ⟨by rw [hpk, hkey], ?_, ?_⟩
  · refine Vector.ext fun b hb => Vector.ext fun i hi => ?_
    simp only [Vector.getElem_ofFn, ofChains, chainOf, rightInitialState]
    rw [globalIndicesRevealResult_revealed_of_mem _ topEndIndices _ _
        (mem_topEndIndices ⟨i, hi⟩ ⟨b, hb⟩), Option.getD_some, ← hends ⟨b, hb⟩ ⟨i, hi⟩,
      ofDigest_toDigest]
  · refine Vector.ext fun e he => ?_
    rw [Vector.getElem_ofFn]
    exact (hcommitments ⟨e, he⟩).symm

/-- The first state of the right-hand program has the relation with the ledger. -/
theorem rightStartRelLedger (j : StartLaw) : RightStartRelLedger j := by
  intro hj hfree z hz r table hmatch y hy
  rw [simulate_eagerTrace_rightInitial, support_pure, Set.mem_singleton_iff] at hy
  subst hy
  have hsource := (hj.2.2 z hz).1
  have hwarm : z.1 ∈ support ((simulateQ HashSpec.romImpl WarmKeys).run ∅) := by
    rw [← OracleComp.support_eq_of_evalDistEq hj.1, support_map]
    exact ⟨z, hz, rfl⟩
  have hfound := found_of_warmKeys z.1 hwarm
  have hbound : z.1.1.2.bound = fun _ => none :=
    (keyGenFromIdeal_resolves _ _ _ hsource.2.2.2.2.2.1).2.2.1
  have hstep := stepStart_of_starts j hj z hz ((r.view, table), r.edgeHigh) hmatch.1 hmatch.2.1
  rw [← rightInitialState_monitored z r table hmatch] at hstep
  refine ⟨rightPublicKey_rightInitialState z r table hmatch hsource.1, ⟨⟨hstep, hbound, hfound,
    rfl, hmatch.2.2.1, hmatch.2.2.2.1⟩, ?_, ?_⟩, hazardCount_liftGlobalChainTrace_reveal _ _⟩
  · change LedgerInvariant z.2 z.1.1.1 z.1.1.2 z.1.1.2 z.1.2 [] []
    refine ⟨hsource, ⟨List.nodup_nil, fun _ h => by simp at h, fun _ _ _ h => by simp at h⟩,
      fun _ h => by simp at h, fun e m hb => ?_⟩
    change z.1.1.2.bound e = some m at hb
    simp [hbound] at hb
  · change EncodingLinked z.2.secretKey [] z.1.2
      (liftGlobalChainTrace (globalIndicesRevealTrace table topEndIndices)).encodingActions
    rw [encodingActions_liftGlobalChainTrace]
    exact encodingLinked_start _ _ (hfree z hz)

end LeanXmssStaged.CappedChain
