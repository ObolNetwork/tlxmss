module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationSeed
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationTrace
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.LedgerTwoLanes
public import EthLib.Cryptography.Proofs.Xmss.Security.XmssSecurity.Proof.CappedJointExactLoss

/-!
# Proofs: the instrumented run and the expected counts of the second lane

The instrumented run is one law with the ledger of the bindings and the trace of the adversary.
The structural target is masked at the sampled warm cache, and `SignerMovesNothing` states that a
replay of the signer then costs nothing.
The cached selection is charged with a guard on the prefix before its binding.
Both charges of the second lane count calls of one run, and they share its two query budgets.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal
open OracleComp.ProgramLogic.Relational

namespace LeanXmssStaged.CappedChain

open XmssSecurity (CappedEncodingMonitor.IsEncodingHashQuery Concrete.CacheView.encodingInput
    Concrete.precomputedSignWithEncoding Ghost.expectedSimulatedCost_le_of_isQueryBoundP HashInput
    HashOutput HashSpec LeafIndex OracleWorld Rom.AdaptiveFreshDigestCollisionWith
    Rom.IsRelevantHashQuery SecretKey SigningCacheTrace TargetSum.ValidDigest digestBits
    encodingHashQuery_structuralQuery_disjoint encodingInputLeafIndex? expectedSimulatedCost
    expectedSimulatedCost_add expectedSimulatedCost_indicator expectedSimulatedQueryCount
    expectedSimulatedQueryCount_or_of_disjoint isQueryBoundP_liftM_hashSpec
    keygenStructuralTargetInput romImpl truncateHash)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability

/-- The adversary of the staged game. -/
abbrev AdvD := SufCma.Adversary HashSpec RequestA Xmss.Message PublicKeyA AnswerA

/-! ## The masked structural target -/

/-- The target map `T`, masked at the cache `warm`. An input of `warm` stays in place. -/
def afterWarmTarget (warm : QueryCache HashSpec) (T : HashInput → HashInput)
    (u : HashInput) : HashInput :=
  if (warm u).isNone then T u else u

/-- An input of the warm cache is not moved by the masked target. -/
theorem afterWarmTarget_of_cached {warm : QueryCache HashSpec} {u : HashInput}
    (h : warm u ≠ none) (T : HashInput → HashInput) : afterWarmTarget warm T u = u := by
  simp [afterWarmTarget, h]

/-- An input that the masked target moves is moved by the target. -/
theorem moved_of_afterWarmTarget {warm : QueryCache HashSpec} {T : HashInput → HashInput}
    {u : HashInput} (h : afterWarmTarget warm T u ≠ u) : T u ≠ u := by
  unfold afterWarmTarget at h
  split at h
  · exact h
  · exact absurd rfl h

/-- A fresh collision against `warm` is the same event for the target and for its mask at
`warm`. Each witness is outside `warm`, so the mask does not change its target. -/
theorem adaptiveFresh_afterWarmTarget_iff (warm final : QueryCache HashSpec)
    (T : HashInput → HashInput) :
    Rom.AdaptiveFreshDigestCollisionWith warm final T ↔
      Rom.AdaptiveFreshDigestCollisionWith warm final (afterWarmTarget warm T) := by
  have h : ∀ u, warm u = none → afterWarmTarget warm T u = T u := fun u hu => by
    simp [afterWarmTarget, hu]
  constructor
  · rintro ⟨u, o, t, hfinal, hfresh, htarget, hdigest⟩
    exact ⟨u, o, t, hfinal, hfresh, by rw [h u hfresh]; exact htarget,
      by rw [h u hfresh]; exact hdigest⟩
  · rintro ⟨u, o, t, hfinal, hfresh, htarget, hdigest⟩
    rw [h u hfresh] at htarget hdigest
    exact ⟨u, o, t, hfinal, hfresh, htarget, hdigest⟩

/-- The structural target of the model key generation of a start. -/
noncomputable def structuralTarget (z : Input × View) : HashInput → HashInput :=
  keygenStructuralTargetInput z.2.secretKey z.2.cache

/-- The structural target of a start, masked at its warm cache. -/
noncomputable def maskedTarget (z : Input × View) : HashInput → HashInput :=
  afterWarmTarget z.1.2 (structuralTarget z)

/-- A structural collision is a fresh collision against the warm cache with the masked target,
after a clean start. -/
theorem maskedCollision_of_cleanStart {j : StartLaw} (hclean : CleanStructuralWarmStart j)
    {z : Input × View} (hz : z ∈ support j) {final : QueryCache HashSpec}
    (hbase : z.2.cache ≤ z.1.2) (hwarm : z.1.2 ≤ final)
    (h : Rom.AdaptiveFreshDigestCollisionWith z.2.cache final (structuralTarget z)) :
    Rom.AdaptiveFreshDigestCollisionWith z.1.2 final (maskedTarget z) :=
  (adaptiveFresh_afterWarmTarget_iff _ _ _).1
    (structuralCollision_of_cleanStart hclean hz hbase hwarm h)

/-! ## The instrumented run -/

/-- The instrumented run is the prepared run with the ledger of the instrumented signer and
with the trace of the adversary. -/
noncomputable def instrumentedRun (j : StartLaw) (a : AdvD) : ProbComp Instrumented :=
  (fun z => ((((z.1.1.1.1, (z.1.1.1.2.1.1.1, z.1.1.1.2.1.2), z.1.1.1.2.2), z.1.1.2), z.1.2),
    z.2, z.1.1.1.2.1.1.2)) <$> ledgerPreparedRun j (withTrace a.main) checkTraced

/-- The result of the prepared run of the adversary with a trace, in an instrumented result. -/
def tracedOf (x : Instrumented) :
    (((PublicKeyA × StateE) × ((SufCma.Forgery Xmss.Message AnswerA × List Event) × SLog) × Bool) ×
      QueryCache HashSpec) × View :=
  (((x.1.1.1.1, ((x.1.1.1.2.1.1, x.2.2), x.1.1.1.2.1.2), x.1.1.1.2.2), x.1.1.2), x.1.2)

/-- Without its ledger, the instrumented run is the prepared run of the adversary with a
trace. -/
theorem instrumentedRun_traced (j : StartLaw) (a : AdvD) :
    tracedOf <$> instrumentedRun j a = preparedRun j (withTrace a.main) checkTraced := by
  rw [← ledgerPreparedRun_erase, instrumentedRun, Functor.map_map]
  rfl

/-- Without the trace of the adversary, the instrumented run is the prepared run with the
ledger. The ledger stays in the result. -/
theorem instrumentedRun_ledger (j : StartLaw) (a : AdvD) :
    (fun x : Instrumented => (x.1, x.2.1)) <$> instrumentedRun j a =
      ledgerPreparedRun j a.main (SufCma.checkForgery schemeEager) := by
  rw [instrumentedRun, Functor.map_map]
  simp only [ledgerPreparedRun, map_bind]
  refine bind_congr fun xv => ?_
  conv_rhs => rw [← withTrace_erase a.main xv.1.1.1]
  simp [simulateQ_map, StateT.run_map, checkTraced, bind_map_left]

/-! ## The guard of the prefix -/

/-- The request of an event is an `opening` or a `sign` at leaf index `e`.
The first such request of a trace is the binding of `e`. -/
def bindsLeaf (e : Xmss.LeafIndex) : Event → Bool
  | .request (.opening e' _) _ => e' == e
  | .request (.sign e' _) _ => e' == e
  | _ => false

/-- The events of a trace before the binding of leaf index `e`. -/
def beforeBinding (trace : List Event) (e : Xmss.LeafIndex) : List Event :=
  trace.takeWhile fun event => !bindsLeaf e event

/-- A guess of a seed stays a guess when the trace goes on. -/
theorem seedGuess_append {key : IdealKey} {publicKey : PublicKeyA} {before : List Event}
    (h : SeedGuess key publicKey before) (after : List Event) :
    SeedGuess key publicKey (before ++ after) := by
  obtain ⟨b, input, output, rest, rfl, hcases⟩ := h
  exact ⟨b, input, output, rest ++ after, by simp, hcases⟩

/-- A guess before a binding is a guess of the whole trace. -/
theorem seedGuess_of_beforeBinding {key : IdealKey} {publicKey : PublicKeyA} {trace : List Event}
    {e : Xmss.LeafIndex} (h : SeedGuess key publicKey (beforeBinding trace e)) :
    SeedGuess key publicKey trace := by
  have h' := seedGuess_append h (trace.dropWhile fun event => !bindsLeaf e event)
  rwa [beforeBinding, List.takeWhile_append_dropWhile] at h'

/-- The events before a binding do not change when the trace goes on after the binding.
So the guard of a binding is fixed at the binding. -/
theorem beforeBinding_append (trace later : List Event) (e : Xmss.LeafIndex)
    (h : ∃ event ∈ trace, bindsLeaf e event = true) :
    beforeBinding (trace ++ later) e = beforeBinding trace e := by
  induction trace with
  | nil => simp at h
  | cons event rest ih =>
      by_cases hb : bindsLeaf e event = true
      · simp [beforeBinding, List.takeWhile, hb]
      · have hrest : ∃ event ∈ rest, bindsLeaf e event = true := by
          obtain ⟨x, hx, hxb⟩ := h
          rcases List.mem_cons.1 hx with rfl | hx
          · exact absurd hxb hb
          · exact ⟨x, hx, hxb⟩
        have := ih hrest
        simp only [beforeBinding] at this ⊢
        simp [List.takeWhile, hb, this]

/-- In a guarded cached selection, a binding of the ledger has a cached selection collision.
The trace before that binding has no guess of a seed. -/
def GuardedSelection (x : Instrumented) : Prop :=
  ∃ t ∈ x.2.1, t.CachedSelectionCollision x.1.2.secretKey x.1.1.2 ∧
    ¬ SeedGuess x.1.1.1.1.2.key x.1.1.1.1.1
      (beforeBinding x.2.2 (ofLeafIndex t.request.leafIndex))

/-- A cached selection of a run with no guess is a guarded cached selection. -/
theorem guardedSelection_of_noSeedGuess {x : Instrumented} (h : CachedSelection x)
    (hguess : NoSeedGuess x) : GuardedSelection x := by
  obtain ⟨t, ht, hcollision⟩ := h
  exact ⟨t, ht, hcollision, fun hg => hguess (seedGuess_of_beforeBinding hg)⟩

/-! ## The expected counts of one run -/

/-- An own query of the adversary in a class of the queries of the game. -/
def IsOwnQuery (R : OracleWorld.Domain → Prop) : AdversarySpec.Domain → Prop
  | .inl t => R t
  | .inr _ => False

noncomputable instance (R : OracleWorld.Domain → Prop) : DecidablePred (IsOwnQuery R) :=
  Classical.decPred _

/-- The state of the count is the state of the instrumented signer and the oracle cache. -/
abbrev CountState := LedgerState × QueryCache HashSpec

/-- The oracles of the adversary with the instrumented signer, on one state. -/
noncomputable def countImpl (v : View) : QueryImpl AdversarySpec (StateT CountState ProbComp) :=
  fun t => StateT.mk fun s =>
    (fun x => (x.1.1, (x.1.2, x.2))) <$> ((ledgerImpl v t).run s.1).run s.2

/-- The first state of the count at a start. -/
def countStart (z : Input × View) : CountState := ((z.1.1.2, [], []), z.1.2)

/-- The class of the bottom encoding inputs. -/
abbrev encodingClass (z : Input × View) : OracleWorld.Domain → Prop :=
  CappedEncodingMonitor.IsEncodingHashQuery z.2.secretKey.parameter

/-- The class of the inputs that the masked structural target of a start moves. -/
abbrev structuralClass (z : Input × View) : OracleWorld.Domain → Prop :=
  Rom.IsRelevantHashQuery fun u => maskedTarget z u ≠ u

/-- The expected number of own calls of the adversary in a class, from a start. -/
noncomputable def ownCount (R : OracleWorld.Domain → Prop) [DecidablePred R] (z : Input × View)
    (a : AdvD) : ℝ≥0∞ :=
  expectedSimulatedCost (countImpl z.2) (fun input _ => if IsOwnQuery R input then 1 else 0)
    (a.main z.1.1.1) (countStart z)

/-- The run of the adversary with the instrumented signer, from a start. -/
noncomputable def countRun (z : Input × View) (a : AdvD) :
    ProbComp (SufCma.Forgery Xmss.Message AnswerA × CountState) :=
  (simulateQ (countImpl z.2) (a.main z.1.1.1)).run (countStart z)

/-- The expected number of calls of the check in a class, after the run of the adversary. -/
noncomputable def checkCount (R : OracleWorld.Domain → Prop) [DecidablePred R] (z : Input × View)
    (a : AdvD) : ℝ≥0∞ :=
  ∑' y, Pr{let x ← countRun z a}[x = y] *
    expectedSimulatedQueryCount romImpl R
      (SufCma.checkForgery schemeEager z.1.1.1 (y.1, y.2.1.2.1)) y.2.2

/-- The expected charge of a class for a start law: the mean of the own calls and of the calls of
the check. -/
noncomputable def expectedCharge (j : StartLaw) (a : AdvD)
    (R : Input × View → OracleWorld.Domain → Prop) [∀ z, DecidablePred (R z)] : ℝ≥0∞ :=
  ∑' z, Pr{let s ← j}[s = z] * (ownCount (R z) z a + checkCount (R z) z a)

/-- No input is a bottom encoding input and an input that the masked structural target moves. -/
theorem encoding_structural_disjoint (z : Input × View) (t : OracleWorld.Domain) :
    ¬ (encodingClass z t ∧ structuralClass z t) := by
  rintro ⟨hencoding, hstructural⟩
  refine encodingHashQuery_structuralQuery_disjoint z.2.secretKey z.2.cache t ⟨hencoding, ?_⟩
  cases t with
  | inl n => exact hstructural.elim
  | inr u =>
      have hmoved : maskedTarget z u ≠ u := hstructural
      exact moved_of_afterWarmTarget (T := structuralTarget z) hmoved

/-- The own calls of two disjoint classes share the budget of the own hash calls. -/
theorem ownCount_add_le (z : Input × View) (a : AdvD) (q : ℕ) {R S : OracleWorld.Domain → Prop}
    [DecidablePred R] [DecidablePred S] (hdisjoint : ∀ t, ¬ (R t ∧ S t))
    (hR : ∀ n, ¬ R (.inl n)) (hS : ∀ n, ¬ S (.inl n))
    (hadv : IsQueryBoundP (a.main z.1.1.1) (SufCma.IsAdversaryHash HashSpec RequestA AnswerA) q) :
    ownCount R z a + ownCount S z a ≤ q := by
  unfold ownCount
  refine (expectedSimulatedCost_add _ _ _ _ _).symm.trans_le
    (Ghost.expectedSimulatedCost_le_of_isQueryBoundP _
      (p := SufCma.IsAdversaryHash HashSpec RequestA AnswerA) (fun input _ => ?_) _ q _ hadv)
  rcases input with (n | x) | request
  · simp [IsOwnQuery, hR n, hS n]
  · have hhash : SufCma.IsAdversaryHash HashSpec RequestA AnswerA (Sum.inl (Sum.inr x)) := by
      simp [SignatureAlg.IsHashQuery]
    rw [ite_eq_left hhash]
    by_cases hr : R (.inr x)
    · have hs : ¬ S (.inr x) := fun hs => hdisjoint _ ⟨hr, hs⟩
      simp [IsOwnQuery, hr, hs]
    · by_cases hs : S (.inr x) <;> simp [IsOwnQuery, hr, hs]
  · simp [IsOwnQuery]

/-- The check of a forgery makes at most 172 hash calls. -/
def CheckQueryBound : Prop :=
  ∀ (p : OracleWorld.Domain → Prop) [DecidablePred p] (publicKey : PublicKeyA)
    (y : SufCma.Forgery Xmss.Message AnswerA × SLog),
    IsQueryBoundP (SufCma.checkForgery schemeEager publicKey y) p 172

/-- The check of a forgery makes at most 172 hash calls, in each class of the queries. -/
theorem checkQueryBound : CheckQueryBound := by
  intro p _ publicKey y
  have hH : ∀ x, IsQueryBoundP (Xmss.Unforgeability.H x : OracleComp HashSpec _)
      (fun u => p (.inr u)) 1 := fun _ => (isQueryBoundP_map_iff _ _ _).2
    ((isQueryBoundP_query_iff (spec := HashSpec) _ _ 1).2 fun _ => Nat.one_pos)
  have hverify : IsQueryBoundP (verifyA Xmss.Unforgeability.H publicKey y.1.message
      y.1.signature : OracleComp HashSpec Bool) (fun u => p (.inr u)) 172 := by
    cases y.1.signature with
    | signature s => exact EthLib.Cryptography.Xmss.isQueryBoundP_verifyWith hH _ _ _
    | opening e seed =>
        exact (isQueryBoundP_bind (n := 1) (m := 0)
          (isQueryBoundP_bind (n := 1) (m := 0) (hH _) fun _ _ => isQueryBoundP_pure _ _ _)
          fun _ _ => isQueryBoundP_pure _ _ _).mono (by omega)
    | tree data => exact isQueryBoundP_pure _ _ _
    | found randomizer codeword => exact isQueryBoundP_pure _ _ _
  exact isQueryBoundP_bind (n := 172) (m := 0) (isQueryBoundP_liftM_hashSpec _ hverify)
    fun _ _ => isQueryBoundP_pure _ _ _

/-- The calls of the check in two disjoint classes share the budget of the check. -/
theorem checkCount_add_le (z : Input × View) (a : AdvD)
    {R S : OracleWorld.Domain → Prop} [DecidablePred R] [DecidablePred S]
    (hdisjoint : ∀ t, ¬ (R t ∧ S t)) : checkCount R z a + checkCount S z a ≤ 172 := by
  unfold checkCount
  rw [← tsum_add]
  calc _ ≤ ∑' y, Pr{let x ← countRun z a}[x = y] * (172 : ℝ≥0∞) := tsum_le_tsum fun y => by
        rw [← mul_add]
        refine mul_le_mul' le_rfl ?_
        rw [← expectedSimulatedQueryCount_or_of_disjoint romImpl R S hdisjoint,
          ← expectedSimulatedCost_indicator]
        exact_mod_cast Ghost.expectedSimulatedCost_le_of_isQueryBoundP romImpl
          (fun _ _ => le_rfl) _ 172 y.2.2 (checkQueryBound _ z.1.1.1 (y.1, y.2.1.2.1))
    _ ≤ 172 := by
        rw [ENNReal.tsum_mul_right]
        exact mul_le_of_le_one_left' (OracleComp.tsum_prEvent_le_one _)

/-! ## The two charges of the second lane -/

/-- The warm cache of each start has no bottom encoding input. -/
def EncodingFreeStart (j : StartLaw) : Prop :=
  ∀ z ∈ support j, ∀ (u : HashInput) (e : LeafIndex),
    encodingInputLeafIndex? z.2.secretKey.parameter u = some e → z.1.2 u = none

/-- The selection law of the actual binding step of the instrumented signer.

The request and the cache `pre` are fixed before the draw. The base of the binding is fresh. -/
def BindingSelectionLaw : Prop :=
  ∀ (v : View) (st : StateE) (q : RequestA) (e : Xmss.LeafIndex) (m : Xmss.Message)
    (pre : QueryCache HashSpec), newBinding st q = some (e, m) →
    v.secretKey.parameter = toDigest st.key.publicParam → FreshBase pre st.key e m →
    selectionLaw v.secretKey (toLeafIndex e) (toMessage m) pre
      ((fun z => searchedEntry v e m (z.1.found e) pre z.2) <$>
        (simulateQ HashSpec.romImpl
          (liftM (st.bindWith (search Xmss.Unforgeability.H) e m) :
            OracleComp OracleWorld StateE)).run pre)

/-- The selection law of the search at a fresh base gives the law of the actual binding
step. The entry of the binding has the randomizer of the search. -/
theorem bindingSelectionLaw_of_searchLaw (hlaw : SearchLawAtFreshBase) : BindingSelectionLaw := by
  intro v st q e m pre hnew hparameter hfresh
  have hbound : st.bound e ≠ some m := by
    intro h
    cases q <;> simp [newBinding] at hnew
    all_goals
      obtain ⟨hnone, rfl, rfl⟩ := hnew
      rw [h] at hnone
      cases hnone
  refine EvalDistEq.trans (.of_eq ?_) (hlaw st.key v.secretKey pre e m hparameter hfresh)
  rw [bindWith_search_new Xmss.Unforgeability.H st e m hbound]
  simp only [searchRun, liftM_map, simulateQ_map, StateT.run_map, Functor.map_map]
  refine congrArg (fun f => f <$> _) (funext fun x => ?_)
  cases x.1 <;> simp [searchedEntry, Concrete.precomputedSignWithEncoding]

/-- The facts of a ledger that the two lanes read.

The cache of a search grows. Each selected input is in the cache after its search, with a valid
digest. A search adds no other encoding input with a valid digest. -/
structure LedgerFacts (secretKey : SecretKey) (bs : SigningCacheTrace) : Prop where
  mono : ∀ entry ∈ bs, entry.initialCache ≤ entry.finalCache
  cached : bs.SuccessfulEncodingsCached secretKey
  valid : ∀ entry ∈ bs, ∀ signature output, entry.signature = some signature →
    entry.finalCache (Concrete.CacheView.encodingInput secretKey.parameter
      entry.request.leafIndex (entry.request.message, signature.randomness)) = some output →
    TargetSum.ValidDigest (truncateHash output)
  preserves : bs.PreservesOtherValidEncodingInputs secretKey

/-- The facts of a ledger give the valid selection of `cachedSelection_event_le`. -/
theorem LedgerFacts.selectedValid {secretKey : SecretKey} {bs : SigningCacheTrace}
    (h : LedgerFacts secretKey bs) : bs.SelectedValid secretKey :=
  fun entry hentry signature hsignature o ho =>
    h.valid entry hentry signature o hsignature (h.mono entry hentry ho)

/-- The ledger of each instrumented prepared run has the facts of a ledger. -/
def LedgerSelectionFacts (j : StartLaw) : Prop :=
  Starts j → ∀ (a : AdvD),
    ∀ z ∈ support (ledgerPreparedRun j a.main (SufCma.checkForgery schemeEager)),
      LedgerFacts z.1.2.secretKey z.2

/-- The charge of the guarded cached selection.

A win with a guarded cached selection costs the expected number of bottom encoding calls of the
adversary and of the check, over `2^128`. The bound `q < 2^127` is on the own hash calls. -/
def GuardedSelectionCount (j : StartLaw) : Prop :=
  Starts j → EncodingFreeStart j → ∀ (q : ℕ) (a : AdvD),
    (∀ pk, IsQueryBoundP (a.main pk) (SufCma.IsAdversaryHash HashSpec RequestA AnswerA) q) →
    q < 2 ^ 127 →
    Pr{let x ← instrumentedRun j a}[x.1.1.1.2.2 = true ∧ GuardedSelection x] ≤
      expectedCharge j a encodingClass / ((2 ^ digestBits : ℕ) : ℝ≥0∞)

/-- The signer moves no input of the masked structural target.

At each state of the source after a start, a request makes no call in the structural class of
that start. A replay of a rejected top trial is in the warm cache, so the mask keeps it. -/
def SignerMovesNothing (j : StartLaw) : Prop :=
  Starts j → ∀ z ∈ support j, ∀ (st : StateE) (c : QueryCache HashSpec) (l : SLog),
    SourceAt z.2 z.1.1.1 z.1.1.2 st c l → z.1.2 ≤ c → ∀ q : RequestA,
      expectedSimulatedQueryCount romImpl (structuralClass z) (schemeEager.sign st q) c = 0

/-- A call at an input of the warm cache is not in the structural class of the start. -/
theorem not_structuralClass_of_cached (z : Input × View) {u : HashInput} (h : z.1.2 u ≠ none) :
    ¬ structuralClass z (.inr u) := fun hmoved =>
  hmoved (afterWarmTarget_of_cached h (structuralTarget z))

/-- The charge of the structural collision.

A win with a structural collision costs the expected number of moved calls, over `2^128`.
The moved calls are those of the adversary and of the check. No bound of the adversary is used. -/
def StructuralCount (j : StartLaw) : Prop :=
  Starts j → CleanStructuralWarmStart j → ∀ a : AdvD,
    Pr{let x ← instrumentedRun j a}[x.1.1.1.2.2 = true ∧ StructuralCollision x] ≤
      expectedCharge j a structuralClass / ((2 ^ digestBits : ℕ) : ℝ≥0∞)

end LeanXmssStaged.CappedChain
