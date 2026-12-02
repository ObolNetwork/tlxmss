module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationLedgerCount
public import EthLib.Cryptography.Proofs.Xmss.Security.XmssSecurity.Proof.MarginalCoupling

/-!
# Proofs: the coupling of the first lane with the binding ledger

The left side of the coupling runs the instrumented signer, so its state has the ledger.
The relation of the two states has an encoding clause. It links each entry of the ledger and each
new encoding input of the cache to the actions of the encoding monitor.
A returned-encoding collision with no cached selection is then a hit of the encoding monitor.
One enforced hit covers the hidden value and that collision.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal
open OracleComp.ProgramLogic.Relational

namespace LeanXmssStaged.CappedChain

open XmssSecurity (CappedEncodingMonitor.runObserved
    CappedEncodingMonitor.runObserved_empty_eq_true_of_query_before_sign_of_valid
    CappedEncodingMonitor.runObserved_empty_eq_true_of_sign_before_query_of_valid
    CappedEncodingMonitor.validObservedSignLeafIndices
    Concrete.CacheView.digestAt_eq_of_cache_eq_some Concrete.CacheView.encodingHash
    Concrete.CacheView.encodingInput Concrete.CacheView.encodingInput_injective Digest
    EncodingActionTrace EncodingMonitor.State.empty FirstLaneOracleSimulation.ActionTrace
    FirstLaneOracleSimulation.CombinedHit FirstLaneOracleSimulation.ObservedAction
    FirstLaneOracleSimulation.eagerExperiment FirstLaneOracleSimulation.eagerTraceImpl
    FirstLaneOracleSimulation.enforceHazardTrace
    FirstLaneOracleSimulation.enforceHazardTrace_eq_self_of_count_le
    FirstLaneOracleSimulation.hazardCount FreshSigningActionsRepresented HashInput HashSpec
    LeafIndex PMF.fst_mem_support_map PMF.snd_mem_support_map PostSigningQueriesRepresented
    RevealProbeOracleSimulation.advanceObserved_eq_none_append
    RevealProbeOracleSimulation.advanceObserved_eq_none_iff_runObserved_eq_true SecretKey
    Signature SigningCacheEntry SigningCacheTrace TargetSum.ValidDigest
    UnsignedEncodingEntriesRepresented digestBits encodingInputLeafIndex?
    encodingInputLeafIndex?_encodingInput exists_pmf_of_relTriple
    mem_support_of_mem_support_outputPMF relTriple_of_pmf
    relTriple_simulateQ_bind_bounded_firstLane relTriple_with_support truncateHash)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability

/-! ## The encoding clause -/

/-- An encoding input at the leaf index of a fresh selection can be in the cache before the
search. Then it has a query action before the sign action of the selection. -/
def PreSigningQueriesRepresented (secretKey : SecretKey) (signingTrace : SigningCacheTrace)
    (actions : EncodingActionTrace) : Prop :=
  ∀ entry ∈ signingTrace, ∀ signature signedOutput targetInput targetOutput,
    entry.signature = some signature →
    entry.initialCache
        (Concrete.CacheView.encodingInput secretKey.parameter entry.request.leafIndex
          (entry.request.message, signature.randomness)) = none →
    entry.finalCache
        (Concrete.CacheView.encodingInput secretKey.parameter entry.request.leafIndex
          (entry.request.message, signature.randomness)) = some signedOutput →
    encodingInputLeafIndex? secretKey.parameter targetInput = some entry.request.leafIndex →
    entry.initialCache targetInput = some targetOutput →
    ∃ before middle after,
      actions = before ++ [.query entry.request.leafIndex targetOutput] ++ middle ++
        [.sign entry.request.leafIndex signedOutput] ++ after

/-- The encoding clause of the relation reads the ledger `bs` and the cache `c` of the source.
It links them to the actions of the encoding monitor on the right side. -/
structure EncodingLinked (secretKey : SecretKey) (bs : SigningCacheTrace)
    (c : QueryCache HashSpec) (actions : EncodingActionTrace) : Prop where
  -- A fresh selection has its sign action.
  fresh : FreshSigningActionsRepresented secretKey bs actions
  -- An encoding input at a leaf index with no entry has its query action.
  unsigned : UnsignedEncodingEntriesRepresented secretKey.parameter ∅ c bs actions
  -- An input that the cache has before a fresh selection has its query action before the sign.
  before : PreSigningQueriesRepresented secretKey bs actions
  -- An input that the cache gets after a fresh selection has its query action after the sign.
  after : PostSigningQueriesRepresented secretKey bs c actions
  -- The valid sign actions are at the leaf indices of the ledger, in order.
  valid : (CappedEncodingMonitor.validObservedSignLeafIndices actions).Sublist bs.leafIndices

/-- The clause holds at a start with no bottom encoding input in the warm cache. -/
theorem encodingLinked_start (secretKey : SecretKey) (warm : QueryCache HashSpec)
    (hfree : ∀ (u : HashInput) (e : LeafIndex),
      encodingInputLeafIndex? secretKey.parameter u = some e → warm u = none) :
    EncodingLinked secretKey [] warm [] where
  fresh := fun entry hentry => by simp at hentry
  unsigned := fun e _ u output hleaf _ hcached => by
    rw [hfree u e hleaf] at hcached
    cases hcached
  before := fun entry hentry => by simp at hentry
  after := fun _ entry hentry => by simp at hentry
  valid := List.nil_sublist _

/-! ## The relation and the two step statements, with the ledger -/

/-- The end of the eager game with the instrumented signer. -/
noncomputable def leftFinishLedger (pk : PublicKeyA) (y : SufCma.Forgery Xmss.Message AnswerA)
    (s : CountState) :
    ProbComp (((SufCma.Forgery Xmss.Message AnswerA × SLog) × Bool) × CountState) :=
  (fun x => (((y, s.1.2.1), x.1), (s.1, x.2))) <$>
    (simulateQ HashSpec.romImpl (SufCma.checkForgery schemeEager pk (y, s.1.2.1))).run s.2

/-- The relation of the two states at a trace, with the ledger.

It is `RightRel` on the state with no ledger, the invariant of the ledger and the encoding clause.
The ledger invariant excludes an entry at an unbound leaf index. -/
def RightRelLedger (v : View) (table : GlobalChainValueIndex → Digest) (pk : PublicKeyA)
    (initial : StateE) (r : RightStart) (left : CountState) (right : RightState)
    (trace : FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex) : Prop :=
  RightRel v table pk initial r ((left.1.1, left.1.2.1), left.2) right trace ∧
  LedgerInvariant v pk initial left.1.1 left.2 left.1.2.1 left.1.2.2 ∧
  EncodingLinked v.secretKey left.1.2.2 left.2 trace.encodingActions

/-- The first state of the right-hand program has the relation with the ledger. -/
def RightStartRelLedger (j : StartLaw) : Prop :=
  Starts j → EncodingFreeStart j → ∀ z ∈ support j,
    ∀ (r : RightStart) (table : GlobalChainValueIndex → Digest), StartMatches z r table →
    ∀ y ∈ support ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        (rightInitial r)).run),
      rightPublicKey r y.1 = z.1.1.1 ∧
      RightRelLedger z.2 table z.1.1.1 z.1.1.2 r (countStart z) y.1 y.2 ∧
      FirstLaneOracleSimulation.hazardCount y.2 = 0

/-- One step of the adversary couples, with the ledger, with equal answers or a hit. -/
def RightStepCouplingLedger : Prop :=
  ∀ (v : View) (table : GlobalChainValueIndex → Digest) (pk : PublicKeyA) (initial : StateE)
    (r : RightStart) (used : ℕ) (input : AdversarySpec.Domain)
    (left : CountState) (right : RightState)
    (trace : FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex),
    RightRelLedger v table pk initial r left right trace →
    FirstLaneOracleSimulation.hazardCount trace ≤ used →
    RelTriple ((countImpl v input).run left)
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        ((rightImpl r input).run right)).run)
      (fun x y =>
        (x.1 = y.1.1 ∧ RightRelLedger v table pk initial r x.2 y.1.2 (trace ++ y.2) ∧
          FirstLaneOracleSimulation.hazardCount (trace ++ y.2) ≤ used + stepCost input) ∨
        (FirstLaneOracleSimulation.CombinedHit table (trace ++ y.2) ∧
          FirstLaneOracleSimulation.hazardCount (trace ++ y.2) ≤ used + stepCost input))

/-- The check of the forgery couples with the ledger, at two limits. -/
def RightTerminalCouplingLedger (countLimit hitLimit : ℕ) : Prop :=
  ∀ (v : View) (table : GlobalChainValueIndex → Digest) (pk : PublicKeyA) (initial : StateE)
    (r : RightStart) (y : SufCma.Forgery Xmss.Message AnswerA) (used fuel : ℕ)
    (left : CountState) (right : RightState)
    (trace : FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex),
    172 ≤ fuel → RightRelLedger v table pk initial r left right trace →
    FirstLaneOracleSimulation.hazardCount trace ≤ used → used + fuel ≤ countLimit →
    RelTriple (leftFinishLedger pk y left)
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table) (rightFinish r pk y right)).run)
      (fun x z =>
        (x.1 = z.1.1 ∧ RightRelLedger v table pk initial r x.2 z.1.2 (trace ++ z.2) ∧
          FirstLaneOracleSimulation.hazardCount (trace ++ z.2) ≤ countLimit) ∨
        FirstLaneOracleSimulation.CombinedHit table
          (FirstLaneOracleSimulation.enforceHazardTrace hitLimit (trace ++ z.2)))

/-- The check of the forgery couples with the ledger, for each count limit below the hit
limit. -/
def RightTerminalOrderedLedger : Prop :=
  ∀ countLimit hitLimit : ℕ, countLimit ≤ hitLimit → RightTerminalCouplingLedger countLimit hitLimit

/-! ## The form of the adaptive induction, with the ledger -/

/-- The budget of a program of the adversary is its own hash calls and 172 for the check. -/
def RightBudgetLedger {α : Type} (computation : OracleComp AdversarySpec α) (fuel : ℕ)
    (_ : CountState) : Prop :=
  IsQueryBoundP computation (SufCma.IsAdversaryHash HashSpec RequestA AnswerA) (fuel - 172) ∧
    172 ≤ fuel

/-! ## The coupling with the ledger and the single hit -/

/-- A winning signature has a returned-encoding collision, and no binding of the ledger selected
its randomizer from its cache with a partner. -/
def uncachedWin (z : (Outcome × View) × SigningCacheTrace) : Prop :=
  z.1.1.1.2.2 = true ∧
    (∃ s, z.1.1.1.2.1.1.signature = .signature s ∧
      ReturnedEncodingCollision z.1.1 z.1.2 s) ∧
    ¬ ∃ t ∈ z.2, t.CachedSelectionCollision z.1.2.secretKey z.1.1.2

/-- An uncached returned-encoding collision is a hit of the encoding monitor, with the
encoding clause. The statement has no probability. -/
def UncachedHit : Prop :=
  ∀ (z : (Outcome × View) × SigningCacheTrace) (actions : EncodingActionTrace),
    ledgerPrefix z.1.1.1.2.1.2 z.2 z.1.1.2 → LedgerFacts z.1.2.secretKey z.2 →
    EncodingLinked z.1.2.secretKey z.2 z.1.1.2 actions → uncachedWin z →
    CappedEncodingMonitor.runObserved EncodingMonitor.State.empty actions = true

/-- The encoding clause turns an uncached returned-encoding collision into a hit.

The entry of the returned signature has a fresh selection, so it has its sign action. The forged
input has a query action before that sign action or after it. A search adds no other valid input.
-/
theorem uncachedHit : UncachedHit := by
  rintro z actions hprefix hfacts hlinked ⟨-, ⟨s, -, hcollision⟩, hnot⟩
  dsimp only [ReturnedEncodingCollision] at hcollision
  obtain ⟨m, t, hlog, hne, a, b, ha, hb, hdigest⟩ := hcollision
  obtain ⟨entry, hentry, hrequest, hsignature⟩ := hprefix.2.2 s.leafIndex m t hlog
  have hleaf : entry.request.leafIndex = toLeafIndex s.leafIndex := by rw [hrequest]
  have hmessage : entry.request.message = toMessage m := by rw [hrequest]
  rw [← hleaf] at ha hb
  rw [← hmessage] at ha hne
  have hcaches := hprefix.2.1 entry hentry
  have hfreshSelected : entry.initialCache
      (Concrete.CacheView.encodingInput z.1.2.secretKey.parameter entry.request.leafIndex
        (entry.request.message, (toSignature t).randomness)) = none := by
    by_contra hsome
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hsome
    have hxa : x = a := Option.some.inj ((hcaches.1 hx).symm.trans ha)
    exact hnot ⟨entry, hentry, toSignature t, x, _, b, hsignature, hx, hb, Ne.symm hne,
      hxa ▸ hdigest⟩
  obtain ⟨output, -, -, hfinalSelected, -⟩ :=
    hlinked.fresh entry hentry (toSignature t) hsignature hfreshSelected
  have houtput : output = a := Option.some.inj ((hcaches.2 hfinalSelected).symm.trans ha)
  subst houtput
  have hvalidSigned : TargetSum.ValidDigest (truncateHash output) :=
    hfacts.valid entry hentry _ _ hsignature hfinalSelected
  have hvalidForged : TargetSum.ValidDigest (truncateHash b) := hdigest ▸ hvalidSigned
  have hnodup : (CappedEncodingMonitor.validObservedSignLeafIndices actions).Nodup :=
    hlinked.valid.nodup hprefix.1
  have hleafIndex := encodingInputLeafIndex?_encodingInput z.1.2.secretKey.parameter
    entry.request.leafIndex
    (toMessage z.1.1.1.2.1.1.message, (toSignature s).randomness)
  cases hinitial : entry.initialCache
      (Concrete.CacheView.encodingInput z.1.2.secretKey.parameter entry.request.leafIndex
        (toMessage z.1.1.1.2.1.1.message, (toSignature s).randomness)) with
  | some x =>
      have hxb : x = b := Option.some.inj ((hcaches.1 hinitial).symm.trans hb)
      subst hxb
      obtain ⟨before, middle, after, hactions⟩ := hlinked.before entry hentry (toSignature t)
        output _ x hsignature hfreshSelected hfinalSelected hleafIndex hinitial
      rw [hactions] at hnodup ⊢
      exact CappedEncodingMonitor.runObserved_empty_eq_true_of_query_before_sign_of_valid _ _ _ _
        _ _ hvalidForged hvalidSigned hdigest.symm hnodup
  | none =>
      cases hfinal : entry.finalCache
          (Concrete.CacheView.encodingInput z.1.2.secretKey.parameter entry.request.leafIndex
            (toMessage z.1.1.1.2.1.1.message, (toSignature s).randomness)) with
      | some y =>
          have hyb : y = b := Option.some.inj ((hcaches.2 hfinal).symm.trans hb)
          subst hyb
          obtain ⟨encoding, hdecode⟩ := hvalidForged
          have hnone := hfacts.preserves entry hentry (toSignature t) hsignature
            entry.request.leafIndex
            (toMessage z.1.1.1.2.1.1.message, (toSignature s).randomness) encoding
            (by rw [Concrete.CacheView.encodingHash,
              Concrete.CacheView.digestAt_eq_of_cache_eq_some hfinal]; exact hdecode)
            (fun h => hne (Concrete.CacheView.encodingInput_injective _ _ h)) hinitial
          rw [hfinal] at hnone
          cases hnone
      | none =>
          obtain ⟨before, middle, after, hactions⟩ := hlinked.after hprefix.1 entry hentry
            (toSignature t) output
            (Concrete.CacheView.encodingInput z.1.2.secretKey.parameter entry.request.leafIndex
              (toMessage z.1.1.1.2.1.1.message, (toSignature s).randomness))
            b hsignature hfreshSelected hfinalSelected hleafIndex hfinal hb
          rw [hactions] at hnodup ⊢
          exact CappedEncodingMonitor.runObserved_empty_eq_true_of_sign_before_query_of_valid _ _ _
            _ _ _ hvalidSigned hvalidForged hdigest hnodup

/-- A relational triple holds with the supports of its two computations. -/
theorem relTriple_with_support {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
    [OracleSpec.UniformAnswerMeasure spec₁] [OracleSpec.UniformAnswerMeasure spec₂] {α β : Type}
    {oa : OracleComp spec₁ α} {ob : OracleComp spec₂ β} {R : α → β → Prop}
    (h : RelTriple oa ob R) :
    RelTriple oa ob (fun a b => R a b ∧ a ∈ support oa ∧ b ∈ support ob) := by
  classical
  obtain ⟨c, h₁, h₂, hR⟩ := exists_pmf_of_relTriple h
  exact relTriple_of_pmf oa ob c h₁ h₂ fun pair hpair => ⟨hR pair hpair,
    mem_support_of_mem_support_outputPMF (h₁ ▸ PMF.fst_mem_support_map hpair),
    mem_support_of_mem_support_outputPMF (h₂ ▸ PMF.snd_mem_support_map hpair)⟩

end LeanXmssStaged.CappedChain
