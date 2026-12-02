module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.SourceContract

/-!
# Proofs: the steps and the end of the endpoint contract of the staged signer

Each step starts from the source relation, the monitored relation and the coverage at one cache.
A `tree` and a `sign` reveal the chain values that the record adds, and nothing else.
The prepared run starts from the start law and has the public law of the actual run.
A winning signature of the prepared run has its decodes, and its top chain event has an origin.
-/

@[expose] public section

open OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational

namespace LeanXmssStaged.CappedChain

open XmssSecurity (CappedTop.keygenTopTargetInput ChainIndex ChainKey
    Concrete.CacheReplay.topPartFromCache Concrete.CacheView.encodingHash
    Concrete.CacheView.keyLeafInput Concrete.CacheView.topEncodingHash Concrete.bottomRoot
    Concrete.materializePrecomputation Concrete.precomputedSignWithEncoding Digest Encoding
    HashInput HashOutput HashSpec OracleWorld RevealProbeOracleSimulation.eagerTraceImpl
    Rom.AdaptiveFreshDigestCollisionWith SecretKey TargetSum.decodeDigest TopIndex
    chainEndpointDigit keygenKeyLeafTargetInput topKeyOf topLifetime)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability
open DeterministicSigning (Resolves)

/-! ## The start of a step -/

/-- The start of each step.

The source relation and the stable coupling of the model key generation hold.
The monitored relation and the coverage by the record hold at the same cache and log. -/
def StepStart (v : View) (w : StableRight) (pk : PublicKeyA) (initial st : StateE)
    (c : QueryCache HashSpec) (l : SLog) (s : GlobalMonitoredCausalState) : Prop :=
  SourceAt v pk initial st c l ∧
  ProgrammedGlobalChainKeygenBaseHighStableRelation v w ∧
  v ∈ support trajectoryProgrammedGlobalChainKeygen ∧
  w.1.1 ∈ support trajectoryProgrammedGlobalChainKeygen ∧
  GlobalMonitoredFilteredStateRelation v w.1 c s ∧
  GlobalMonitoredCausalStateCovered {i | Released c v.secretKey (releaseEntries l) i} s

/-! ## A `tree` -/

/-- The leaf hash of each key of an answered tree has one output in the source and in the model.

The monitored state answers it from its cache, or redirects it to the value of key generation. -/
def LeafAnswer (v : View) (w : StableRight) (c : QueryCache HashSpec)
    (n : GlobalMonitoredCausalState) (b : TopIndex) : Prop :=
  ∀ k : Fin topLifetime, let e : ChainKey := .inl (leafOfTreeKey b k)
    let ends : ChainIndex → Digest := fun i => v.table (i, e, chainEndpointDigit)
    let u : HashInput := Concrete.CacheView.keyLeafInput v.secretKey.parameter e ends
    ∃ h : HashOutput, c u = some h ∧
      n.causal.keygenCache
          (keygenKeyLeafTargetInput w.1.1.secretKey n.causal.keygenCache u) = some h ∧
      globalFilteredCausalAttackerHashPlan w.1.1.secretKey u n.causal =
        (if (n.causal.cache u).isNone then GlobalFilteredCausalHashPlan.redirect h
         else GlobalFilteredCausalHashPlan.cached h)

/-- A `tree` of the eager signer has the postcondition of `TreeStepPost` and the leaf answers.

`SourceStep` gives the source relation after the request. -/
def TreeStep : Prop :=
  ∀ (v : View) (w : StableRight) (pk : PublicKeyA) (initial st : StateE)
    (c : QueryCache HashSpec) (l : SLog) (s : GlobalMonitoredCausalState) (b : TopIndex),
    StepStart v w pk initial st c l s →
    ∀ x ∈ support ((simulateQ HashSpec.romImpl (schemeEager.sign st (.tree b))).run c),
      let n := treeStepNext w.1.2 v.secretKey b s
      TreeStepPost v w.1 st.key b l s x.1.1 x.2 n ∧
        (x.1.1.isSome → LeafAnswer v w x.2 n b)

/-! ## A request other than `tree` -/

/-- The random oracle draws of a request other than `tree`, the search of a new binding. -/
noncomputable def bindingDraws (st : StateE) : RequestA → OracleComp OracleWorld StateE
  | .opening e m | .sign e m =>
      if st.refuses e m then pure st
      else liftM (st.bindWith (search Xmss.Unforgeability.H) e m)
  | _ => pure st

/-- The chain values that a `sign` with a signature gives out.

These are the bottom suffix from the codeword of the cache, and the top suffix. -/
noncomputable def signReleaseIndices (cache : QueryCache HashSpec) (secretKey : SecretKey) :
    RequestA → Option AnswerA → List GlobalChainValueIndex
  | .sign e m, some (.signature signature) =>
      (match TargetSum.decodeDigest (Concrete.CacheView.encodingHash cache secretKey.parameter
          (toLeafIndex e) (toMessage m, (toSignature signature).randomness)) with
        | some encoding => (Finset.univ.filter fun index : GlobalChainValueIndex =>
            index.2.1 = .inl (toLeafIndex e) ∧ encoding index.1 ≤ index.2.2).toList
        | none => []) ++
      (match secretKey.topSigned (topKeyOf (toLeafIndex e)) with
        | some (_, topEncoding) => (Finset.univ.filter fun index : GlobalChainValueIndex =>
            index.2.1 = .inr (topKeyOf (toLeafIndex e)) ∧ topEncoding index.1 ≤ index.2.2).toList
        | none => [])
  | _, _ => []

/-- The monitored state after a request other than `tree`.

It reveals the coordinates of `signReleaseIndices` that the state does not have yet. -/
noncomputable def signStepNext (table : GlobalChainValueIndex → Digest)
    (cache : QueryCache HashSpec) (secretKey : SecretKey) (q : RequestA) (reply : Option AnswerA)
    (state : GlobalMonitoredCausalState) : GlobalMonitoredCausalState :=
  let indices := (signReleaseIndices cache secretKey q reply).filter fun index =>
    (state.causal.revealed index).isNone
  ⟨globalIndicesRevealResult table indices state.causal,
    state.trace ++ globalIndicesRevealTrace table indices⟩

/-- A signature reply is the signature of the model key at the codeword of the cache. -/
def SignReplyMatches (v : View) (c : QueryCache HashSpec) (e : Xmss.LeafIndex) (m : Xmss.Message)
    (reply : Option AnswerA) : Prop :=
  ∀ signature, reply = some (.signature signature) →
    signature.leafIndex = e ∧
    (v.secretKey.topSigned (topKeyOf (toLeafIndex e))).isSome ∧
    ∃ encoding, TargetSum.decodeDigest (Concrete.CacheView.encodingHash c v.secretKey.parameter
        (toLeafIndex e) (toMessage m, (toSignature signature).randomness)) = some encoding ∧
      toSignature signature = Concrete.precomputedSignWithEncoding
        (Concrete.materializePrecomputation v.cache v.secretKey) (toLeafIndex e)
        (toSignature signature).randomness encoding

/-- The public reply of a request other than `tree`, from the state before it, the state after its
binding and the view.

`OrdinaryReply` occurs only in the postcondition. The binding computation takes the source state.
The adaptive right-hand signer must produce the reply from its own state. -/
def OrdinaryReply (v : View) (before after : StateE) :
    RequestA → Option AnswerA
  | .opening e m =>
      if before.refuses e m then none
      else some (.opening e (before.key.seed .bottom e))
  | .find e m =>
      if before.bound e = some m then
        (after.found e).map fun f => .found f.1 f.2
      else none
  | .sign e m =>
      let i := toLeafIndex e
      if before.refuses e m || (v.secretKey.topSigned (topKeyOf i)).isNone then none
      else (after.found e).map fun f =>
        let enc : Encoding := fun k => f.2[k.val]
        let sk := Concrete.materializePrecomputation v.cache v.secretKey
        .signature (ofSignature i (Concrete.precomputedSignWithEncoding sk i
          (toRandomness f.1) enc))
  | .tree _ => none

/-- One request other than `tree` of a handler keeps the start of a step.

The only draws are the search of a new binding, and the monitored cache makes the same draws.
The reply is `OrdinaryReply`.
A signature reveals exactly the coordinates of `signReleaseIndices` that were hidden. -/
def OrdinaryStepAtOf (sign : StateE → RequestA → OracleComp OracleWorld (Option AnswerA × StateE))
    (q : RequestA) : Prop :=
  ∀ (v : View) (w : StableRight) (pk : PublicKeyA) (initial st : StateE)
    (c : QueryCache HashSpec) (l : SLog) (s : GlobalMonitoredCausalState),
    StepStart v w pk initial st c l s →
    RelTriple ((simulateQ HashSpec.romImpl (sign st q)).run c)
      ((simulateQ HashSpec.romImpl (bindingDraws st q)).run s.causal.cache)
      fun x y =>
        x.1.2.bound = y.1.bound ∧ x.1.2.found = y.1.found ∧
        x.1.1 = OrdinaryReply v st y.1 q ∧
        (∀ e m, q = .sign e m → SignReplyMatches v x.2 e m x.1.1) ∧
        StepStart v w pk initial x.1.2 x.2 (l ++ [⟨q, x.1.1⟩])
          (signStepNext w.1.2 x.2 v.secretKey q x.1.1 ⟨s.causal.setCache y.2, s.trace⟩)

/-- One request other than `tree` of the eager signer keeps the start of a step. -/
def OrdinaryStepAt (q : RequestA) : Prop := OrdinaryStepAtOf schemeEager.sign q

/-! ## An own hash call -/

/-- An own hash call keeps the start of a step, or the monitor is bad.

It is `relTriple_programmed_monitoredGlobalAttackerHashQuery_until_hit` with the source relation and
the coverage in its good postcondition. -/
def OwnHashStep : Prop :=
  ∀ (v : View) (w : StableRight) (pk : PublicKeyA) (initial st : StateE)
    (c : QueryCache HashSpec) (l : SLog) (s : GlobalMonitoredCausalState) (input : HashInput),
    StepStart v w pk initial st c l s →
    RelTriple
      ((randomOracle input).run c)
      ((monitorGlobalCausalTrace fun causalState =>
        (simulateQ (RevealProbeOracleSimulation.eagerTraceImpl w.1.2)
          ((globalCausalAttackerHashQueryFromHigh (globalChainValueHighTableOfEdges w.2)
            w.1.1.secretKey input).run causalState)).run).run s)
      (fun x y => (x.1 = y.1 ∧ StepStart v w pk initial st x.2 l y.2) ∨ y.2.bad w.1.2)

/-! ## The prepared run -/

/-- The run of the eager game from a start law.

It returns the keys, the output of the adversary with its log and the result of `post`.
It also returns the final cache and the view of the model key generation. -/
noncomputable def preparedRun {α β : Type} (j : StartLaw)
    (main : PublicKeyA → OracleComp (OracleWorld + SufCma.SigningSpec RequestA AnswerA) α)
    (post : PublicKeyA → α × SLog → OracleComp OracleWorld β) :
    ProbComp ((((PublicKeyA × StateE) × (α × SLog) × β) × QueryCache HashSpec) × View) := do
  let (x, v) ← j
  let r ← (simulateQ HashSpec.romImpl (do
    let y ← runWithSigner schemeEager (main x.1.1) x.1.2
    let b ← post x.1.1 y
    pure (x.1, y, b))).run x.2
  pure (r, v)

/-- The prepared run has the law of the actual run, for the result with initial keys.

The result with initial keys is the initial keys, the output of the adversary, its log and the
result of `post`. Only the public key goes to `main`. The initial state stays in the result as a
witness of the proof. -/
def PublicTransport (j : StartLaw) : Prop :=
  ∀ {α β : Type}
    (main : PublicKeyA → OracleComp (OracleWorld + SufCma.SigningSpec RequestA AnswerA) α)
    (post : PublicKeyA → α × SLog → OracleComp OracleWorld β),
    (fun r => r.1) <$> stagedRun main post =ᵈ (fun z => z.1.1) <$> preparedRun j main post

/-! ## A winning signature -/

/-- The result of a run with the check of the forgery, and its final cache. -/
abbrev Outcome := (((PublicKeyA × StateE) ×
  (SufCma.Forgery Xmss.Message AnswerA × SLog) × Bool) × QueryCache HashSpec)

/-- The postcondition of a winning signature.

- The cache `r.2` of the verification has the decodes of both layers.
- In the cache `c`, the forgery has the honest top part, or a hidden top event.
- A top chain event has an honest top value outside the record, or a fresh collision. -/
def WinPost (r : Outcome) (v : View) (c : QueryCache HashSpec) : Prop :=
  ∀ s : Xmss.Signature, r.1.2.2 = true → r.1.2.1.1.signature = .signature s →
    let e := toLeafIndex s.leafIndex
    let p := v.secretKey.parameter
    let m := toMessage r.1.2.1.1.message
    let f := toSignature s
    let b := topKeyOf e
    ∃ bot enc, TargetSum.decodeDigest (Concrete.CacheView.encodingHash r.2 p e
      (m, f.randomness)) = some bot ∧
      let root := forgedBottomRoot r.2 p e bot f
      TargetSum.decodeDigest (Concrete.CacheView.topEncodingHash r.2 p b
        (root, f.top.randomness)) = some enc ∧
      ((root = Concrete.bottomRoot c v.secretKey b ∧
        f.top = Concrete.CacheReplay.topPartFromCache c v.secretKey b ∧
        (v.secretKey.topSigned b).isSome) ∨
        ∃ ev, TopHiddenBadEventOccurs c v.secretKey b root f.top enc ev) ∧
      ∀ i, TopHiddenBadEventOccurs c v.secretKey b root f.top enc (.chain i) →
        (BelowEnd (enc i) ∧ f.top.chainValue i = v.table (i, .inr b, enc i) ∧
          ¬ Released r.2 v.secretKey (releaseEntries r.1.2.1.2) (i, .inr b, enc i)) ∨
        Rom.AdaptiveFreshDigestCollisionWith v.cache r.2
          (CappedTop.keygenTopTargetInput v.secretKey v.cache)

/-! ## The end obligation -/

/-- Each result of a start law of `Starts` is the start of a step, at the state `startAt`. -/
theorem stepStart_of_starts (j : StartLaw) (hj : Starts j) (z : Input × View)
    (hz : z ∈ support j) (w : StableRight)
    (hw : ProgrammedGlobalChainKeygenBaseHighStableRelation z.2 w)
    (hwSupport : w.1.1 ∈ support trajectoryProgrammedGlobalChainKeygen) :
    StepStart z.2 w z.1.1.1 z.1.1.2 z.1.1.2 z.1.2 [] (startAt z.2 w z.1.2) := by
  obtain ⟨-, hright, hpost⟩ := hj
  obtain ⟨hsource, hmonitor⟩ := hpost z hz
  have hview : z.2 ∈ support trajectoryProgrammedGlobalChainKeygen := by
    rw [← OracleComp.support_eq_of_evalDistEq hright, support_map]
    exact ⟨z, hz, rfl⟩
  exact ⟨hsource, hw, hview, hwSupport, (hmonitor w hw hwSupport).1, (hmonitor w hw hwSupport).2⟩

end LeanXmssStaged.CappedChain
