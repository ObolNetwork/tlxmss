module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.EndpointSteps
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.SourceTrees
public import EthLib.Cryptography.Proofs.Xmss.Security.XmssSecurity.Proof.EncodingLemmas

/-!
# Proofs: bad variants that the endpoint contract rejects

A handler that passes `SourceStepAt` has the reply and the next state of the eager signer.
Relabelled openings, packed signatures and permuted codewords break the contract.
A winning signature with no encoding call in the cache has no postcondition.
The start law gives the premises of the first step, so the step statements are not empty.
-/

@[expose] public section

open OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational

namespace LeanXmssStaged.CappedChain

open XmssSecurity (Concrete.CacheView.digestAt Concrete.CacheView.encodingHash
    Concrete.CacheView.encodingInput HashSpec OracleWorld TargetSum.decodeDigest_zero_eq_none
    TopIndex relTriple_with_support)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability
open DeterministicSigning (Resolves)

/-! ## One public reply -/

/-- A handler that passes `SourceStepAt` has the reply and the next state of the eager signer,
at each source state and at equal caches.

So a handler that changes a public reply, as a codeword of `find`, does not pass. -/
theorem reply_eq_of_sourceStepAt
    (sign : StateE → RequestA → OracleComp OracleWorld (Option AnswerA × StateE)) (q : RequestA)
    (hstep : SourceStepAt sign q) (v : View) (pk : PublicKeyA) (initial st : StateE)
    (c : QueryCache HashSpec) (l : SLog) (hs : SourceAt v pk initial st c l)
    (x y : (Option AnswerA × StateE) × QueryCache HashSpec)
    (hx : x ∈ support ((simulateQ HashSpec.romImpl (sign st q)).run c))
    (hy : y ∈ support ((simulateQ HashSpec.romImpl (schemeEager.sign st q)).run c))
    (hcache : x.2 = y.2) :
    x.1.1 = y.1.1 ∧ x.1.2.toStateA = y.1.2.toStateA := by
  have hleft := (hstep v pk initial st c l hs x hx).1
  rw [hcache] at hleft
  exact Prod.mk.inj (hleft.unique (sourceStep q v pk initial st c l hs y hy).1)

/-! ## A relabelled `opening` -/

/-- The reply with each opening moved to the next leaf index. -/
def relabelOpening : Option AnswerA → Option AnswerA
  | some (.opening leafIndex seed) => some (.opening (leafIndex + 1) seed)
  | reply => reply

/-- The eager signer with relabelled openings.

Its draws, its bindings and its states are those of the eager signer. -/
noncomputable def signRelabelled (st : StateE) (q : RequestA) :
    OracleComp OracleWorld (Option AnswerA × StateE) :=
  (fun r => (relabelOpening r.1, r.2)) <$> schemeEager.sign st q

/-- A relabelled `opening` does not replay `answerA`, at each state that answers it. -/
theorem not_resolves_signRelabelled (st : StateE) (c : QueryCache HashSpec) (e : Xmss.LeafIndex)
    (m : Xmss.Message) (hr : st.refuses e m = false)
    (x : (Option AnswerA × StateE) × QueryCache HashSpec)
    (hx : x ∈ support ((simulateQ HashSpec.romImpl (signRelabelled st (.opening e m))).run c)) :
    ¬ Resolves x.2 (answerA Xmss.Unforgeability.H st.toStateA (.opening e m))
      (x.1.1, x.1.2.toStateA) := by
  simp only [signRelabelled, schemeEager_sign_opening st e m hr, Functor.map_map, simulateQ_map,
    StateT.run_map, support_map, Set.mem_image] at hx
  obtain ⟨y, -, rfl⟩ := hx
  rw [answerA_opening st.toStateA e m hr]
  intro h
  have heq := congrArg Prod.fst h.pure_inv
  simp only [relabelOpening, Option.some.injEq, AnswerA.opening.injEq, and_true] at heq
  exact absurd heq (by simp)

/-- The signer with relabelled openings breaks `SourceStepAt` at each source state that answers
an opening. -/
theorem not_sourceStepAt_signRelabelled (v : View) (pk : PublicKeyA) (initial st : StateE)
    (c : QueryCache HashSpec) (l : SLog) (hs : SourceAt v pk initial st c l) (e : Xmss.LeafIndex)
    (m : Xmss.Message) (hr : st.refuses e m = false) :
    ¬ SourceStepAt signRelabelled (.opening e m) := by
  intro hstep
  obtain ⟨x, hx⟩ := support_nonempty
    ((simulateQ HashSpec.romImpl (signRelabelled st (.opening e m))).run c)
  exact not_resolves_signRelabelled st c e m hr x hx (hstep v pk initial st c l hs x hx).1

/-- No start law of `Starts` has a signer with relabelled openings that passes `SourceStepOf`.

A start law has a result, and each leaf index is unbound at key generation. -/
theorem not_exists_starts_sourceStepOf_signRelabelled :
    ¬ (∃ j : StartLaw, Starts j ∧ SourceStepOf signRelabelled) := by
  rintro ⟨j, hj, hstep⟩
  obtain ⟨z, hz⟩ := support_nonempty j
  have hs := (hj.2.2 z hz).1
  have hbound : z.1.1.2.bound = fun _ => none :=
    (keyGenFromIdeal_resolves _ _ _ hs.2.2.2.2.2.1).2.2.1
  have hr : z.1.1.2.refuses 0 ⟨0, 0, 0, 0⟩ = false := by simp [StateA.refuses, hbound]
  exact not_sourceStepAt_signRelabelled z.2 z.1.1.1 z.1.1.2 z.1.1.2 z.1.2 [] hs 0 _ hr (hstep _)

/-! ## A changed public reply of an ordinary request -/

/-- A result of the left side of a coupling has a partner on the right side. -/
theorem exists_of_relTriple {α β : Type} {oa : ProbComp α} {ob : ProbComp β}
    {R : α → β → Prop} (h : RelTriple oa ob R) {x : α} (hx : x ∈ support oa) : ∃ y, R x y := by
  have hle := prEvent_le_of_relTriple h (p := fun a => a = x) (q := fun b => R x b)
    fun a b hR ha => ha ▸ hR
  have hpos : 0 < Pr{let a ← oa}[a = x] :=
    pos_iff_ne_zero.2 ((OracleComp.mem_support_iff_prEvent_ne_zero oa x).1 hx)
  obtain ⟨y, -, hy⟩ := (OracleComp.prEvent_pos_iff ob _).1 (lt_of_lt_of_le hpos hle)
  exact ⟨y, hy⟩

/-- The reply with each signature packed into a `tree` answer by a public map. -/
def packSignature (pack : Xmss.Signature → TreeData) : Option AnswerA → Option AnswerA
  | some (.signature signature) => some (.tree (pack signature))
  | reply => reply

/-- The eager signer that answers each signature as a `tree` answer.

Its draws, its bindings and its states are those of the eager signer. -/
noncomputable def signPacked (pack : Xmss.Signature → TreeData) (st : StateE) (q : RequestA) :
    OracleComp OracleWorld (Option AnswerA × StateE) :=
  (fun r => (packSignature pack r.1, r.2)) <$> schemeEager.sign st q

/-- `OrdinaryReply` of a `sign` is never a `tree` answer. -/
theorem ordinaryReply_sign_ne_tree (v : View) (before after : StateE) (e : Xmss.LeafIndex)
    (m : Xmss.Message) (d : TreeData) :
    OrdinaryReply v before after (.sign e m) ≠ some (.tree d) := by
  intro h
  simp only [OrdinaryReply] at h
  split at h
  · cases h
  · cases hf : after.found e <;> simp [hf] at h

/-- The signer that packs each signature into a `tree` answer breaks `OrdinaryStepAtOf`.

The premise `hsucceeds` is pointwise: the eager signer gives a signature at this start. -/
theorem not_ordinaryStepAtOf_signPacked (pack : Xmss.Signature → TreeData) (v : View)
    (w : StableRight) (pk : PublicKeyA) (initial st : StateE) (c : QueryCache HashSpec) (l : SLog)
    (s : GlobalMonitoredCausalState) (hstart : StepStart v w pk initial st c l s)
    (e : Xmss.LeafIndex) (m : Xmss.Message)
    (hsucceeds : ∃ x ∈ support
      ((simulateQ HashSpec.romImpl (schemeEager.sign st (.sign e m))).run c),
      ∃ signature, x.1.1 = some (.signature signature)) :
    ¬ OrdinaryStepAtOf (signPacked pack) (.sign e m) := by
  intro hstep
  obtain ⟨x, hx, signature, hsignature⟩ := hsucceeds
  have hpacked : ((packSignature pack x.1.1, x.1.2), x.2) ∈
      support ((simulateQ HashSpec.romImpl (signPacked pack st (.sign e m))).run c) := by
    simp only [signPacked, simulateQ_map, StateT.run_map, support_map, Set.mem_image]
    exact ⟨x, hx, rfl⟩
  obtain ⟨y, hy⟩ := exists_of_relTriple (hstep v w pk initial st c l s hstart) hpacked
  have hreply := hy.2.2.1
  simp only [hsignature, packSignature] at hreply
  exact ordinaryReply_sign_ne_tree v st y.1 e m (pack signature) hreply.symm

/-- The eager signer that applies a fixed public map to the codeword of each `find`. -/
noncomputable def signPermuted
    (permute : Vector (Fin Xmss.Constants.CHAIN_LENGTH) Xmss.Constants.V →
      Vector (Fin Xmss.Constants.CHAIN_LENGTH) Xmss.Constants.V)
    (st : StateE) (q : RequestA) : OracleComp OracleWorld (Option AnswerA × StateE) :=
  (fun r => (match r.1 with
    | some (.found randomizer codeword) => some (.found randomizer (permute codeword))
    | reply => reply, r.2)) <$> schemeEager.sign st q

/-- The signer that permutes the codeword of a `find` breaks `OrdinaryStepAtOf`.

The premises `hbound`, `hfound` and `hmoves` are pointwise: the request succeeds at this start, and
the map moves its codeword. -/
theorem not_ordinaryStepAtOf_signPermuted
    (permute : Vector (Fin Xmss.Constants.CHAIN_LENGTH) Xmss.Constants.V →
      Vector (Fin Xmss.Constants.CHAIN_LENGTH) Xmss.Constants.V) (v : View)
    (w : StableRight) (pk : PublicKeyA) (initial st : StateE) (c : QueryCache HashSpec) (l : SLog)
    (s : GlobalMonitoredCausalState) (hstart : StepStart v w pk initial st c l s)
    (e : Xmss.LeafIndex) (m : Xmss.Message) (f : Found) (hbound : st.bound e = some m)
    (hfound : st.found e = some f) (hmoves : permute f.2 ≠ f.2) :
    ¬ OrdinaryStepAtOf (signPermuted permute) (.find e m) := by
  intro hstep
  have h := hstep v w pk initial st c l s hstart
  simp only [signPermuted, schemeEager_sign_find, hbound, hfound, ne_eq, not_true_eq_false,
    ite_false, Option.map_some, map_pure, simulateQ_pure, StateT.run_pure, bindingDraws] at h
  obtain ⟨y, ⟨-, -, hreply, -⟩, -, hy⟩ := exists_of_relTriple (relTriple_with_support h)
    (x := ((some (.found f.1 (permute f.2)), st), c)) (by simp)
  simp only [support_pure, Set.mem_singleton_iff] at hy
  subst hy
  simp [OrdinaryReply, hbound, hfound] at hreply
  exact hmoves hreply

/-! ## A garbage signature -/

/-- A winning signature with no bottom encoding call in the cache breaks `WinPost`.

So a verifier that accepts each signature fails the postcondition on a run with no hash call. -/
theorem not_winPost_of_no_encoding_call (r : Outcome) (v : View) (c : QueryCache HashSpec)
    (s : Xmss.Signature) (hwon : r.1.2.2 = true) (hs : r.1.2.1.1.signature = .signature s)
    (hnone : r.2 (Concrete.CacheView.encodingInput v.secretKey.parameter
      (toLeafIndex s.leafIndex) (toMessage r.1.2.1.1.message, (toSignature s).randomness)) = none) :
    ¬ WinPost r v c := by
  intro h
  obtain ⟨bot, enc, hdecode, -⟩ := h s hwon hs
  rw [Concrete.CacheView.encodingHash, Concrete.CacheView.digestAt, hnone,
    TargetSum.decodeDigest_zero_eq_none] at hdecode
  cases hdecode

/-! ## The premises of a step at the start -/

/-- The start of a step has the cache of the view in its cache.

So a relation that excludes it gives no start of a step. -/
theorem StepStart.cache_le {v : View} {w : StableRight} {pk : PublicKeyA} {initial st : StateE}
    {c : QueryCache HashSpec} {l : SLog} {s : GlobalMonitoredCausalState}
    (h : StepStart v w pk initial st c l s) : v.cache ≤ c :=
  h.1.2.1

/-- `TreeStep` applies to a first `tree` at the start. Its premises are those of `Starts`. -/
theorem treeStep_at_start (htree : TreeStep) (j : StartLaw) (hj : Starts j) (z : Input × View)
    (hz : z ∈ support j) (w : StableRight)
    (hw : ProgrammedGlobalChainKeygenBaseHighStableRelation z.2 w)
    (hwSupport : w.1.1 ∈ support trajectoryProgrammedGlobalChainKeygen) (b : TopIndex)
    (x : (Option AnswerA × StateE) × QueryCache HashSpec)
    (hx : x ∈ support
      ((simulateQ HashSpec.romImpl (schemeEager.sign z.1.1.2 (.tree b))).run z.1.2)) :
    let n := treeStepNext w.1.2 z.2.secretKey b (startAt z.2 w z.1.2)
    TreeStepPost z.2 w.1 z.1.1.2.key b [] (startAt z.2 w z.1.2) x.1.1 x.2 n ∧
      (x.1.1.isSome → LeafAnswer z.2 w x.2 n b) :=
  htree z.2 w z.1.1.1 z.1.1.2 z.1.1.2 z.1.2 [] (startAt z.2 w z.1.2) b
    (stepStart_of_starts j hj z hz w hw hwSupport) x hx

end LeanXmssStaged.CappedChain
