module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.Joint.FreshCount
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationLedgerComplete

/-!
# The charge of the match of a commitment and the bound of the fresh event

A match of a public commitment leaves a fresh entry in the final cache that meets a fixed target.

So it costs the expected calls at commitment inputs with another seed over `2^128`.

Under the own-query bound `q` and `q < 2^127`, the fresh event of the start law then costs
`(q + 172) / 2^128`.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal

namespace LeanXmssStaged.CappedChain

open XmssSecurity (HashInput HashOutput HashSpec digestBits expectedSimulatedQueryCount_bind
    expectedSimulatedQueryCount_map truncateHash)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability

/-- A winning check of a forged opening has its commitment input in the cache.

The input has the first half of the public commitment. -/
theorem check_opening_cached (publicKey : PublicKeyA)
    (y : SufCma.Forgery Xmss.Message AnswerA × SLog) {e : UInt32} {seed : Xmss.Digest}
    (hsig : y.1.signature = .opening e seed) (c : QueryCache HashSpec)
    (r : Bool × QueryCache HashSpec)
    (hr : r ∈ support ((simulateQ HashSpec.romImpl
      (SufCma.checkForgery schemeEager publicKey y)).run c)) (hwin : r.1 = true) :
    ∃ o, r.2 (commitmentInput publicKey.publicKey.publicParam e seed) = some o ∧
      publicKey.commitments[e.toNat]? = some (Xmss.halfOf 0 (HashSig.ofOutputLanes o)) := by
  rw [checkForgery_opening publicKey y.1 y.2 e seed hsig, simulateQ_map, StateT.run_map,
    support_map] at hr
  obtain ⟨w, hw, rfl⟩ := hr
  rw [simulateQ_spec_query] at hw
  refine ⟨w.1, romImpl_answer_cached hw, ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hwin
  exact hwin.2.2

/-- A cached commitment input with another seed has the first half of the public commitment. -/
def CachedCommitmentMatch (r : Outcome) : Prop :=
  ∃ (e : UInt32) (seed : Xmss.Digest) (o : HashOutput), seed ≠ r.1.1.2.key.seed .bottom e ∧
    r.2 (commitmentInput r.1.1.1.publicKey.publicParam e seed) = some o ∧
    r.1.1.1.commitments[e.toNat]? = some (Xmss.halfOf 0 (HashSig.ofOutputLanes o))

/-- The target of a commitment input is the first half of the public commitment of its key. -/
noncomputable def commitmentTarget (publicKey : PublicKeyA) (u : HashInput) :
    XmssSecurity.Randomness :=
  (commitmentParts u).elim 0 fun parts =>
    (publicKey.commitments[parts.2.1.toNat]?).elim 0 toRandomness

/-- The first half of an answer at a commitment input is its target, as a truncated answer. -/
theorem truncateHash_eq_commitmentTarget (publicKey : PublicKeyA) (publicParam : Xmss.PublicParam)
    (e : UInt32) (seed : Xmss.Digest) (o : HashOutput)
    (h : publicKey.commitments[e.toNat]? = some (Xmss.halfOf 0 (HashSig.ofOutputLanes o))) :
    truncateHash o = commitmentTarget publicKey (commitmentInput publicParam e seed) := by
  rw [commitmentTarget, commitmentParts_commitmentInput]
  simp only [Option.elim, h]
  exact (show toRandomness (Xmss.halfOf 0 (HashSig.ofOutputLanes o)) = truncateHash o from
    (congrArg toRandomness (halfOf_mod_two_ofOutput o 0)).trans (toRandomness_ofRandomizer _)).symm

/-- The charge of the match of a commitment, with `countImpl_run`. -/
theorem commitmentMatchCount (hrun : CountImplRun) (j : StartLaw) : CommitmentMatchCount j := by
  intro hj hfree a
  have hevent : Pr{let x ← instrumentedRun j a}[x.1.1.1.2.2 = true ∧ CommitmentMatchOf x] ≤
      Pr{let r ← preparedRun j a.main (SufCma.checkForgery schemeEager)}[r.1.1.2.2 = true ∧
        (CachedCommitmentMatch r.1 ∨ ∃ e seed, r.1.1.2.1.1.signature = .opening e seed ∧
          seed ≠ r.1.1.1.2.key.seed .bottom e)] := by
    calc _ ≤ Pr{let x ← instrumentedRun j a}[x.1.1.1.2.2 = true ∧
          (CachedCommitmentMatch x.1.1 ∨ OpeningWithOtherSeed x)] := by
          refine prEvent_mono_of_support _ _ _ fun x hx => ?_
          rintro ⟨hwin, ⟨before, u, o, after, htrace, e, seed, hne, rfl, hc⟩ | hopen⟩
          · refine ⟨hwin, Or.inl ⟨e, seed, o, hne, ?_, hc⟩⟩
            have hx' : tracedOf x ∈ support (preparedRun j (withTrace a.main) checkTraced) := by
              rw [← instrumentedRun_traced, support_map]
              exact ⟨x, hx, rfl⟩
            exact preparedRun_hash_cached j a _ hx' _ _ (by simp [tracedOf, htrace])
          · exact ⟨hwin, Or.inr hopen⟩
      _ = _ := by
          rw [← ledgerPreparedRun_erase, ← instrumentedRun_ledger, prEvent_map, prEvent_map]
          rfl
  refine hevent.trans ?_
  rw [preparedRun, prEvent_bind_eq_tsum, expectedCharge, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  simp only [mul_assoc]
  refine tsum_prEvent_mul_le_of_support _ fun z hz => ?_
  rcases z with ⟨x, v⟩
  have hsource := (hj.2.2 _ hz).1
  rw [bind_pure_comp, prEvent_map]
  refine (prEvent_mono_of_support _ _ _ fun r hr h => ?_).trans
    ((XmssSecurity.Rom.mixed_adaptive_truncated_output_fresh_relevant_hit_from_cache_le_expected _
      (IsOtherCommitment x.1.1.publicKey.publicParam fun e => x.1.2.key.seed .bottom e)
      (commitmentTarget x.1.1) x.2).trans ?_)
  · simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hr
    obtain ⟨y, -, b, hb, hr⟩ := hr
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hr
    obtain ⟨hwin, hmatch⟩ := h
    have hcached : CachedCommitmentMatch ((x.1, y.1, b.1), b.2) := by
      rcases hmatch with hmatch | ⟨e, seed, hsig, hne⟩
      · exact hmatch
      · obtain ⟨o, ho, hc⟩ := check_opening_cached x.1.1 y.1 hsig y.2 b hb hwin
        exact ⟨e, seed, o, hne, ho, hc⟩
    obtain ⟨e, seed, o, hne, ho, hc⟩ := hcached
    exact ⟨_, o, ho, hfree (x, v) hz _ ⟨e, seed, hne, rfl⟩, ⟨e, seed, hne, rfl⟩,
      truncateHash_eq_commitmentTarget x.1.1 _ e seed o hc⟩
  · rw [div_eq_mul_inv]
    refine mul_le_mul' ?_ le_rfl
    rw [expectedSimulatedQueryCount_bind]
    simp only [bind_pure_comp, expectedSimulatedQueryCount_map]
    refine add_le_add ?_ (le_of_eq ?_)
    · rw [runWithSigner, expectedSimulatedQueryCount_map]
      exact count_signerRun_le v x.1.1 x.1.2 _ x.2
        (fun st c _ _ _ q => signer_commitmentClass_eq_zero (x, v) st q c) (a.main x.1.1)
        (x.1.2, [], []) x.2 hsource le_rfl
    · rw [runWithSigner_run_eq hrun (x, v) a, OracleComp.tsum_prEvent_map_mul]
      rfl


/-! ## The warm cache of the start law -/

/-- The warm cache of each start of the start law has no commitment input with another seed.

Its entries are those of the view at the model addresses, and the commitment and top base inputs.
-/
theorem commitmentFreeStart_startLaw : CommitmentFreeStart startLaw := by
  -- The commitment inputs and top base inputs in the warm cache are those of the ideal key.
  rintro z hz u ⟨e, s, hne, rfl⟩
  unfold startLaw at hz
  rw [support_map] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  by_contra hcached
  rcases warmCache_entries x hx _ hcached with h | h
  · refine h (replayRun_none_of_queryBound_zero x.2 (replayKeygen x.1.2.key x.2) _
      (Concrete.honestKeygen_queryBound_zero_unaddressed (idealParameter x.1.2.key)
        (idealSecret x.1.2.key) (idealTopSecret x.1.2.key) (replayTopBase x.1.2.key x.2)) _
      (not_keygenAddressed_commitmentInput _ _ e s))
  · rcases h with ⟨e', h⟩ | ⟨b, h⟩
    · obtain ⟨rfl, rfl⟩ := commitmentInput_inj h
      exact hne rfl
    · exact commitmentInput_ne_thInput _ _ _ _ _ _ h

/-- Under the own-query bound `q` for each public key and `q < 2^127`, the fresh event of the start
law costs at most `(q + 172) / 2^128`. -/
theorem freshEvent_startLaw_le (q : ℕ) (a : AdvD)
    (hadv : ∀ pk, IsQueryBoundP (a.main pk) (SufCma.IsAdversaryHash HashSpec RequestA AnswerA) q)
    (hq : q < 2 ^ 127) :
    Pr{let x ← instrumentedRun startLaw a}[FreshEvent x] ≤
      ((q + 172 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 128 := by
  refine (freshEvent_le startLaw (starts_startLaw viewLaw) encodingFreeStart_startLaw
    cleanStructuralWarmStart_startLaw commitmentFreeStart_startLaw (guardedSelectionCount startLaw)
    (structuralCount (fun v _ oa s c => countImpl_run v oa s c) startLaw)
    (commitmentMatchCount (fun v _ oa s c => countImpl_run v oa s c) startLaw) q a hadv
    hq).trans_eq ?_
  rw [div_eq_mul_inv, ← ENNReal.inv_pow]
  norm_num [digestBits]

end LeanXmssStaged.CappedChain
