module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedInvariantsSteps
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.Reordering

/-!
# The log facts of the staged run of `R A`

`LogInv` holds on each world between two answers of `R`. It gives three statements of
`Statements.lean` with no replay of the hash.

- `signLogged` says that each logged `sign` has the bound message, and its answer is the kept one.
- `signLeaf` says that only a `sign` gives a signature, with the leaf index of the request.
- `admissibleInvariant` says that no leaf index has two `sign` requests.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.StagedRun

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec ofOutputLanes)
open LeanXmssStaged (RequestA AnswerA PublicKeyA StateA IdealKey schemeA answerA
  AdmissibleA signedLeaf keyGenFromIdeal commitmentInput KeyGenFacts)
open ThresholdLeanXmss.Tprf

variable {C : Committee}

-- A hypothesis `z ∈ support prog` used as a term makes Lean unfold the whole program otherwise.
attribute [local irreducible] MonadAttach.support

/-! ## The staged signer -/

/-- The leaf index and the message of a request at a leaf index. -/
def leafMessage : RequestA → Option (LeafIndex × Message)
  | .tree _ => none
  | .opening e m => some (e, m)
  | .find e m => some (e, m)
  | .sign e m => some (e, m)

/-- An answer of `signWithTrials` has the leaf index of its request. -/
theorem signWithTrials_leafIndex (prf : SeedPrf (OracleComp XmssSecurity.HashSpec)) (sk : SecretKey)
    (e : LeafIndex) (m : Message) (result : Except XmssError Signature × SecretKey)
    (h : result ∈ support (Internal.signWithTrials Unforgeability.H prf sk e m (hashTrials Unforgeability.H)))
    (signature : Signature) (hok : result.1 = .ok signature) : signature.leafIndex = e := by
  simp only [Internal.signWithTrials, mem_support_bind_iff] at h
  obtain ⟨found, -, h⟩ := h
  rcases found with _ | ⟨randomizer, chainValues⟩
  · simp only [mem_support_pure_iff] at h
    subst h
    simp at hok
  · simp only [mem_support_bind_iff] at h
    obtain ⟨⟨t, sk'⟩, -, h⟩ := h
    split at h
    · simp only [mem_support_pure_iff] at h
      subst h
      simp only [Except.ok.injEq] at hok
      rw [← hok]
    · simp only [mem_support_pure_iff] at h
      subst h
      simp at hok

/-- The facts of one answer of the staged signer that need no replay of the hash. -/
def SignerStep (st : StateA) (request : RequestA) (answer : Option AnswerA) (next : StateA) : Prop :=
  next.key = st.key ∧
    (next.bound = st.bound ∨ ∃ e m, leafMessage request = some (e, m) ∧ st.refuses e m = false ∧
      next.bound = Function.update st.bound e (some m)) ∧
    (∀ signature, answer = some (.signature signature) → ∃ m, request = .sign signature.leafIndex m) ∧
    (∀ e seed, answer = some (.opening e seed) → seed = st.key.seed .bottom e ∧ ∃ m, request = .opening e m)

theorem signerStep_tree (st : StateA) (b : Fin (2 ^ LAYER_HEIGHT)) (answer : Option AnswerA) (next : StateA)
    (h : (answer, next) ∈ support (answerA Unforgeability.H st (.tree b))) :
    SignerStep st (.tree b) answer next := by
  obtain ⟨hkey, hbound, -⟩ := LeanXmssStaged.answerA_tree_of_mem st b _ h
  have hanswer : answer = none ∨ ∃ data, answer = some (.tree data) := by
    simp only [answerA, mem_support_bind_iff] at h
    obtain ⟨⟨t, sk⟩, -, h⟩ := h
    split at h
    · rw [mem_support_pure_iff] at h
      cases h
      exact .inl rfl
    · rw [mem_support_bind_iff] at h
      obtain ⟨ends, -, h⟩ := h
      rw [mem_support_pure_iff] at h
      cases h
      exact .inr ⟨_, rfl⟩
  refine ⟨hkey, .inl hbound, ?_, ?_⟩ <;> rcases hanswer with rfl | ⟨data, rfl⟩ <;> simp

theorem signerStep_opening (st : StateA) (e : LeafIndex) (m : Message) (answer : Option AnswerA) (next : StateA)
    (h : (answer, next) ∈ support (answerA Unforgeability.H st (.opening e m))) :
    SignerStep st (.opening e m) answer next := by
  simp only [answerA] at h
  split at h
  · simp only [mem_support_pure_iff, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [SignerStep]
  · rename_i hrefuse
    simp only [mem_support_pure_iff, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, .inr ⟨e, m, rfl, by simpa using hrefuse, rfl⟩, by simp, ?_⟩
    intro e' seed h'
    simp only [Option.some.injEq, AnswerA.opening.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    exact ⟨rfl, m, rfl⟩

theorem signerStep_find (st : StateA) (e : LeafIndex) (m : Message) (answer : Option AnswerA) (next : StateA)
    (h : (answer, next) ∈ support (answerA Unforgeability.H st (.find e m))) :
    SignerStep st (.find e m) answer next := by
  simp only [answerA] at h
  split at h
  · simp only [mem_support_pure_iff, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [SignerStep]
  · simp only [mem_support_bind_iff, mem_support_pure_iff, Prod.mk.injEq] at h
    obtain ⟨found, -, rfl, rfl⟩ := h
    refine ⟨rfl, .inl rfl, ?_, ?_⟩ <;> rcases found with _ | ⟨_, _⟩ <;> simp

theorem signerStep_sign (st : StateA) (e : LeafIndex) (m : Message) (answer : Option AnswerA) (next : StateA)
    (h : (answer, next) ∈ support (answerA Unforgeability.H st (.sign e m))) :
    SignerStep st (.sign e m) answer next := by
  simp only [answerA] at h
  split at h
  · simp only [mem_support_pure_iff, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [SignerStep]
  · rename_i hrefuse
    simp only [mem_support_bind_iff, mem_support_pure_iff, Prod.mk.injEq] at h
    obtain ⟨⟨result, sk⟩, hresult, rfl, rfl⟩ := h
    refine ⟨rfl, .inr ⟨e, m, rfl, by simpa using hrefuse, rfl⟩, ?_, ?_⟩
    · intro signature hs
      rcases hr : result with err | σ
      · rw [hr] at hs
        cases hs
      · simp only [hr, Except.toOption, Option.map_some, Option.some.injEq,
          AnswerA.signature.injEq] at hs
        subst hs
        exact ⟨m, by rw [signWithTrials_leafIndex _ _ _ _ _ hresult σ hr]⟩
    · intro e' seed hs
      rcases hr : result with err | σ
      · rw [hr] at hs
        cases hs
      · rw [hr] at hs
        cases hs

/-- The facts of one answer of the staged signer that need no replay of the hash. -/
theorem signerStep (st : StateA) (request : RequestA) (answer : Option AnswerA) (next : StateA)
    (h : (answer, next) ∈ support (answerA Unforgeability.H st request)) :
    SignerStep st request answer next := by
  cases request with
  | tree b => exact signerStep_tree st b answer next h
  | opening e m => exact signerStep_opening st e m answer next h
  | find e m => exact signerStep_find st e m answer next h
  | sign e m => exact signerStep_sign st e m answer next h

/-- One answer of the staged signer in the random-oracle model. -/
theorem sign_facts (st : StateA) (request : RequestA) (cache : HashSpec.QueryCache)
    (answer : Option AnswerA) (next : StateA) (cache' : HashSpec.QueryCache)
    (h : ((answer, next), cache') ∈ support ((simulateQ HashSpec.romImpl (schemeA.sign st request)).run cache)) :
    cache ≤ cache' ∧ (answer, next) ∈ support (answerA Unforgeability.H st request) := by
  have h' := LeanXmssStaged.run_liftM_hash (answerA Unforgeability.H st request) cache ((answer, next), cache') h
  exact ⟨h'.1, h'.2.2⟩

/-! ## Key generation -/

-- The proof follows `LeanXmssStaged.mem_support_keyGenFromIdeal`. A destructuring of the plain
-- support of `keyGenFromIdeal` makes the kernel unfold the `2 ^ 32` commitments.
theorem keyGenFromIdeal_run_state (key : IdealKey) (cache : HashSpec.QueryCache)
    (z : (PublicKeyA × StateA) × HashSpec.QueryCache)
    (hz : z ∈ support ((simulateQ XmssSecurity.HashSpec.randomOracle
      (keyGenFromIdeal Unforgeability.H key)).run cache)) :
    z.1.2.bound = (fun _ => none) ∧ z.1.2.secretKey.cache = [] ∧
      z.1.2.secretKey.publicParam = key.publicParam := by
  simp only [keyGenFromIdeal, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨⟨⟨publicKey, secretKey⟩, c₁⟩, hkeys, ⟨ends, c₂⟩, _hends, ⟨commitments, c₃⟩, _hcommit, rfl⟩ := hz
  simp only [Internal.keyGenFrom, publicParamOf, IdealKey.prf, simulateQ_bind, simulateQ_pure,
    StateT.run_bind, StateT.run_pure, pure_bind, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff] at hkeys
  obtain ⟨x, _hx, h⟩ := hkeys
  simp only [Prod.mk.injEq] at h
  obtain ⟨⟨_hpublic, rfl⟩, _hcache⟩ := h
  exact ⟨rfl, rfl, rfl⟩

theorem schemeA_keyGen : schemeA.keyGen =
    (liftM LeanXmssStaged.sampleIdealKey : OracleComp (unifSpec + HashSpec) IdealKey) >>= fun key =>
      liftM (keyGenFromIdeal Unforgeability.H key) := rfl

/-- The facts of key generation. -/
theorem keyGen_facts (z : (PublicKeyA × StateA) × HashSpec.QueryCache)
    (h : z ∈ support ((simulateQ HashSpec.romImpl schemeA.keyGen).run ∅)) :
    ∃ key, KeyGenFacts key z ∧ z.1.2.bound = (fun _ => none) ∧ z.1.2.secretKey.cache = [] ∧
      z.1.2.secretKey.publicParam = key.publicParam := by
  rw [schemeA_keyGen, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at h
  obtain ⟨p, -, h⟩ := h
  rw [LeanXmssStaged.run_romImpl_liftM] at h
  exact ⟨p.1, LeanXmssStaged.mem_support_keyGenFromIdeal p.1 p.2 z h, keyGenFromIdeal_run_state p.1 p.2 z h⟩

/-! ## The log invariant -/

/-- The log facts on a world, between two answers of `R`. -/
structure LogInv (pk : PublicKeyA) (w : World C) : Prop where
  bound : ∀ entry ∈ w.log, ∀ e m, leafMessage entry.1 = some (e, m) → w.r.bound e = some m
  signs : ∀ entry ∈ w.log, ∀ e m, entry.1 = .sign e m → w.r.signs e = some (signatureOf entry.2)
  admissible : AdmissibleA w.log
  leaf : ∀ entry ∈ w.log, ∀ signature, entry.2 = some (.signature signature) →
    ∃ m, entry.1 = .sign signature.leafIndex m
  signer : ∀ e, w.signer.bound e = none ∨ w.signer.bound e = w.r.bound e
  trees : ∀ b tree seed, w.r.trees b = some (some (tree, seed)) →
    tree.commitments = Vector.ofFn fun k => pk.commitments[(Tsig.bottomKey b k).toNat]?.getD ⟨0, 0⟩

theorem admissibleA_append_of_signedLeaf_none (log : StagedLog) (entry : (_ : RequestA) × Option AnswerA)
    (h : signedLeaf entry.1 = none) : AdmissibleA (log ++ [entry]) ↔ AdmissibleA log := by
  simp [AdmissibleA, List.filterMap_append, h]

/-- The binding of the staged signer after one answer, for a request with the bound message of
`R`. -/
theorem signer_of_step {w : World C} (hsigner : ∀ e, w.signer.bound e = none ∨ w.signer.bound e = w.r.bound e)
    (request : RequestA) (hbound : ∀ e m, leafMessage request = some (e, m) → w.r.bound e = some m)
    {signer : StateA} (hsb : signer.bound = w.signer.bound ∨ ∃ e m, leafMessage request = some (e, m) ∧
      w.signer.refuses e m = false ∧ signer.bound = Function.update w.signer.bound e (some m)) :
    ∀ e, signer.bound e = none ∨ signer.bound e = w.r.bound e := by
  intro e
  rcases hsb with hsb | ⟨e', m', hlm, -, hsb⟩
  · rw [show signer.bound e = w.signer.bound e from congrFun hsb e]
    exact hsigner e
  · rw [hsb]
    by_cases he : e = e'
    · subst he
      rw [Function.update_self, hbound e m' hlm]
      exact .inr rfl
    · rw [Function.update_of_ne he]
      exact hsigner e

/-- A new request at a leaf index with the bound message of `R`, which is no `sign`. -/
theorem LogInv.request {pk : PublicKeyA} {w : World C} (hw : LogInv pk w) (request : RequestA)
    (hbound : ∀ e m, leafMessage request = some (e, m) → w.r.bound e = some m)
    (hsign : signedLeaf request = none) (answer : Option AnswerA) (signer : StateA)
    (hstep : SignerStep w.signer request answer signer) (cache : HashSpec.QueryCache) :
    LogInv pk { w with signer, log := w.log ++ [⟨request, answer⟩], cache } := by
  obtain ⟨-, hsb, hsig, -⟩ := hstep
  refine ⟨?_, ?_, ?_, ?_, ?_, hw.trees⟩
  · intro entry hentry e m h
    rcases List.mem_append.1 hentry with hentry | hentry
    · exact hw.bound entry hentry e m h
    · rw [List.mem_singleton] at hentry
      subst hentry
      exact hbound e m h
  · intro entry hentry e m h
    rcases List.mem_append.1 hentry with hentry | hentry
    · exact hw.signs entry hentry e m h
    · rw [List.mem_singleton] at hentry
      subst hentry
      simp only at h
      simp [h, signedLeaf] at hsign
  · exact (admissibleA_append_of_signedLeaf_none _ _ hsign).2 hw.admissible
  · intro entry hentry σ h
    rcases List.mem_append.1 hentry with hentry | hentry
    · exact hw.leaf entry hentry σ h
    · rw [List.mem_singleton] at hentry
      subst hentry
      exact hsig σ h
  · exact signer_of_step hw.signer request hbound hsb

theorem bound_of_leafMessage {w : World C} {request : RequestA} {e : LeafIndex} {m : Message}
    (hlm : leafMessage request = some (e, m)) (hb : w.r.bound e = some m) :
    ∀ e' m', leafMessage request = some (e', m') → w.r.bound e' = some m' := by
  intro e' m' h
  rw [hlm, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact hb

/-- A new `sign` at a leaf index with no kept answer, for the bound message of `R`. -/
theorem LogInv.sign {pk : PublicKeyA} {w : World C} (hw : LogInv pk w) (e : LeafIndex) (m : Message)
    (hsigns : w.r.signs e = none) (hbound : w.r.bound e = some m) (answer : Option AnswerA) (signer : StateA)
    (hstep : SignerStep w.signer (.sign e m) answer signer) (cache : HashSpec.QueryCache) :
    LogInv pk (⟨{ w.r with signs := Function.update w.r.signs e (some (signatureOf answer)) }, signer,
      w.log ++ [⟨.sign e m, answer⟩], cache⟩ : World C) := by
  obtain ⟨-, hsb, hsig, -⟩ := hstep
  have hfresh : ∀ entry ∈ w.log, ∀ m', entry.1 ≠ .sign e m' := by
    intro entry hentry m' h
    rw [hw.signs entry hentry e m' h] at hsigns
    cases hsigns
  refine ⟨?_, ?_, ?_, ?_, ?_, hw.trees⟩
  · intro entry hentry e' m' h
    rcases List.mem_append.1 hentry with hentry | hentry
    · exact hw.bound entry hentry e' m' h
    · rw [List.mem_singleton] at hentry
      subst hentry
      exact bound_of_leafMessage rfl hbound e' m' h
  · intro entry hentry e' m' h
    rcases List.mem_append.1 hentry with hold | hnew
    · have hne : e' ≠ e := by
        rintro rfl
        exact hfresh entry hold m' h
      simp only [Function.update_of_ne hne]
      exact hw.signs entry hold e' m' h
    · rw [List.mem_singleton] at hnew
      subst hnew
      simp only [RequestA.sign.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Function.update_self]
  · have hadm := hw.admissible
    unfold AdmissibleA at hadm ⊢
    rw [List.map_append, List.filterMap_append, List.nodup_append]
    refine ⟨hadm, by simp [signedLeaf], ?_⟩
    intro a ha b hb
    simp only [List.map_cons, List.map_nil, List.filterMap_cons, signedLeaf, List.filterMap_nil,
      List.mem_singleton] at hb
    subst hb
    rintro rfl
    obtain ⟨request, hrequest', hleaf⟩ := List.mem_filterMap.1 ha
    obtain ⟨entry, hentry, rfl⟩ := List.mem_map.1 hrequest'
    rcases hr : entry.1 with _ | _ | _ | ⟨e', m'⟩ <;> rw [hr] at hleaf <;> simp only [signedLeaf,
      reduceCtorEq, Option.some.injEq] at hleaf
    subst hleaf
    exact hfresh entry hentry m' hr
  · intro entry hentry σ h
    rcases List.mem_append.1 hentry with hentry | hentry
    · exact hw.leaf entry hentry σ h
    · rw [List.mem_singleton] at hentry
      subst hentry
      exact hsig σ h
  · exact signer_of_step hw.signer (.sign e m) (bound_of_leafMessage rfl hbound) hsb

theorem logInv_opening (pk : PublicKeyA) (e : LeafIndex) :
    Triple (LogInv pk) (askOpening e : RM C _) fun _ => LogInv pk := by
  intro w hw z hz
  unfold askOpening at hz
  obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
  rw [mem_support_runW_get] at hy
  subst hy
  dsimp only at hz
  split at hz
  · obtain rfl := eq_of_mem_support_runW_pure hz
    exact hw
  · obtain rfl := eq_of_mem_support_runW_pure hz
    exact hw
  · rename_i m _ hbound
    obtain ⟨⟨answer, w₁⟩, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    obtain ⟨signer, cache, hrun, hw₁⟩ := (mem_support_runW_requestA _ w _).1 hy
    dsimp only at hw₁ hrun hz
    subst hw₁
    obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    rw [mem_support_runW_modify] at hy
    subst hy
    obtain rfl := eq_of_mem_support_runW_pure hz
    have h := hw.request (.opening e m) (bound_of_leafMessage rfl hbound) rfl answer signer
      (signerStep _ _ _ _ (sign_facts _ _ _ _ _ _ hrun).2) cache
    exact ⟨h.bound, h.signs, h.admissible, h.leaf, h.signer, h.trees⟩

theorem logInv_find (pk : PublicKeyA) (e : LeafIndex) :
    Triple (LogInv pk) (askFind e : RM C _) fun _ => LogInv pk := by
  intro w hw z hz
  unfold askFind at hz
  obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
  rw [mem_support_runW_get] at hy
  subst hy
  dsimp only at hz
  split at hz
  · obtain rfl := eq_of_mem_support_runW_pure hz
    exact hw
  · obtain rfl := eq_of_mem_support_runW_pure hz
    exact hw
  · rename_i m _ hbound
    obtain ⟨⟨answer, w₁⟩, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    obtain ⟨signer, cache, hrun, hw₁⟩ := (mem_support_runW_requestA _ w _).1 hy
    dsimp only at hw₁ hrun hz
    subst hw₁
    obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    rw [mem_support_runW_modify] at hy
    subst hy
    obtain rfl := eq_of_mem_support_runW_pure hz
    have h := hw.request (.find e m) (bound_of_leafMessage rfl hbound) rfl answer signer
      (signerStep _ _ _ _ (sign_facts _ _ _ _ _ _ hrun).2) cache
    exact ⟨h.bound, h.signs, h.admissible, h.leaf, h.signer, h.trees⟩

theorem logInv_sign (pk : PublicKeyA) (e : LeafIndex) :
    Triple (LogInv pk) (askSign e : RM C _) fun _ => LogInv pk := by
  intro w hw z hz
  unfold askSign at hz
  obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
  rw [mem_support_runW_get] at hy
  subst hy
  dsimp only at hz
  split at hz
  · obtain rfl := eq_of_mem_support_runW_pure hz
    exact hw
  · obtain rfl := eq_of_mem_support_runW_pure hz
    exact hw
  · rename_i m hsigns hbound
    obtain ⟨⟨answer, w₁⟩, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    obtain ⟨signer, cache, hrun, hw₁⟩ := (mem_support_runW_requestA _ w _).1 hy
    dsimp only at hw₁ hrun hz
    subst hw₁
    obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    rw [mem_support_runW_modify] at hy
    subst hy
    obtain rfl := eq_of_mem_support_runW_pure hz
    exact hw.sign e m hsigns hbound answer signer (signerStep _ _ _ _ (sign_facts _ _ _ _ _ _ hrun).2) cache

theorem logInv_tree (pk : PublicKeyA) (b : Fin (2 ^ LAYER_HEIGHT)) :
    Triple (LogInv pk) (treeR pk b : RM C _) fun result w => LogInv pk w ∧ ∀ tree seed,
      result = some (tree, seed) →
        tree.commitments = Vector.ofFn fun k => pk.commitments[(Tsig.bottomKey b k).toNat]?.getD ⟨0, 0⟩ := by
  intro w hw z hz
  unfold treeR at hz
  obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
  rw [mem_support_runW_get] at hy
  subst hy
  dsimp only at hz
  split at hz
  · rename_i tree htree
    obtain rfl := eq_of_mem_support_runW_pure hz
    refine ⟨hw, fun t s h => hw.trees b t s ?_⟩
    simp only at h
    rw [htree, h]
  · obtain ⟨⟨answer, w₁⟩, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    obtain ⟨signer, cache, hrun, hw₁⟩ := (mem_support_runW_requestA _ w _).1 hy
    dsimp only at hw₁ hrun hz
    subst hw₁
    have h₁ := hw.request (.tree b) (fun _ _ h => by cases h) rfl answer signer
      (signerStep _ _ _ _ (sign_facts _ _ _ _ _ _ hrun).2) cache
    have tail : ∀ (tree? : Option (Tsig.BottomTree × Digest)), (∀ tree seed, tree? = some (tree, seed) →
        tree.commitments = Vector.ofFn fun k => pk.commitments[(Tsig.bottomKey b k).toNat]?.getD ⟨0, 0⟩) →
        z ∈ support (runW ((modify fun st => { st with trees := Function.update st.trees b (some tree?) }) >>=
          fun _ => (pure tree? : RM C _)) { w with signer, log := w.log ++ [⟨.tree b, answer⟩], cache }) →
        LogInv pk z.2 ∧ ∀ tree seed, z.1 = some (tree, seed) →
          tree.commitments = Vector.ofFn fun k => pk.commitments[(Tsig.bottomKey b k).toNat]?.getD ⟨0, 0⟩ := by
      intro tree? htree hz
      obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
      rw [mem_support_runW_modify] at hy
      subst hy
      obtain rfl := eq_of_mem_support_runW_pure hz
      refine ⟨⟨h₁.bound, h₁.signs, h₁.admissible, h₁.leaf, h₁.signer, fun b' t s h => ?_⟩, htree⟩
      by_cases hb : b' = b
      · subst hb
        simp only [Function.update_self, Option.some.injEq] at h
        exact htree t s h
      · simp only [Function.update_of_ne hb] at h
        exact hw.trees b' t s h
    split at hz
    · obtain ⟨⟨pads, w₃⟩, hpads, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
      have hw₃ := runW_probComp _ _ _ hpads
      dsimp only at hw₃ hz
      subst hw₃
      obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
      obtain rfl := eq_of_mem_support_runW_pure hy
      refine tail _ (fun tree seed h => ?_) hz
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    · obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
      obtain rfl := eq_of_mem_support_runW_pure hy
      exact tail none (fun _ _ h => by cases h) hz

/-- The log invariant meets the obligations. -/
theorem logObligations (pk : PublicKeyA) : Obligations (C := C) pk (LogInv pk) where
  frame w w' hw hframe := by
    obtain ⟨hs, hl, -, hb, hsg, -, -, ht, -⟩ := hframe
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hl, hb]
      exact hw.bound
    · rw [hl, hsg]
      exact hw.signs
    · rw [hl]
      exact hw.admissible
    · rw [hl]
      exact hw.leaf
    · rw [hs, hb]
      exact hw.signer
    · rw [ht]
      exact hw.trees
  query t w hw z hz := by
    obtain ⟨c, -, h2⟩ := (mem_support_runW_query t w z).1 hz
    rw [h2]
    exact ⟨hw.bound, hw.signs, hw.admissible, hw.leaf, hw.signer, hw.trees⟩
  opening e := logInv_opening pk e
  find e := (logInv_find pk e).mono (fun _ h => h.1) fun _ _ h => h
  sign e := (logInv_sign pk e).mono (fun _ h => h.1) fun _ _ h => h
  tree b := logInv_tree pk b
  bind w e m hw hm := by
    refine ⟨fun entry hentry e' m' h => ?_, hw.signs, hw.admissible, hw.leaf, fun e' => ?_, hw.trees⟩
    · have hold := hw.bound entry hentry e' m' h
      by_cases he : e' = e
      · subst he
        rw [hm m' hold]
        exact Function.update_self ..
      · exact (Function.update_of_ne he _ _).trans hold
    · by_cases he : e' = e
      · subst he
        dsimp only
        rw [Function.update_self]
        rcases hw.signer e' with h | h
        · exact .inl h
        · rcases hb : w.r.bound e' with _ | m'
          · rw [h, hb]
            exact .inl rfl
          · rw [h, hb, hm m' hb]
            exact .inr rfl
      · dsimp only
        rw [Function.update_of_ne he]
        exact hw.signer e'
  alternative w e combined seed hw _ _ _ :=
    ⟨hw.bound, hw.signs, hw.admissible, hw.leaf, hw.signer, hw.trees⟩

/-- The log invariant holds at the end of each reachable run. -/
theorem logInv_reachable (A : Tsig.Adversary HashSpec C) (trace : StagedTrace C) (h : Reachable A trace) :
    ∃ w, LogInv trace.publicKey w ∧ trace.state = w.r ∧ trace.stagedLog = w.log := by
  obtain ⟨w, hw, hstate, hlog, -⟩ := reachable_induction A (fun pk w => LogInv pk w)
    (fun keys cache sim hkeys => by
      obtain ⟨-, -, hbound, -, -⟩ := keyGen_facts (keys, cache) hkeys
      refine ⟨fun _ h => (by cases h), fun _ h => (by cases h), by simp [AdmissibleA], fun _ h => (by cases h),
        fun e => Or.inl ?_, fun _ _ _ h => (by cases h)⟩
      dsimp only at hbound ⊢
      rw [hbound])
    (fun pk t => keeps_handler (logObligations pk) t) trace h
  exact ⟨w, hw, hstate, hlog⟩

/-! ## The statements -/

/-- `SignLogged`. -/
theorem signLogged : SignLogged C := by
  intro A trace h entry hentry e m hsign
  obtain ⟨w, hw, hstate, hlog⟩ := logInv_reachable A trace h
  rw [hlog] at hentry
  rw [hstate]
  exact ⟨hw.bound entry hentry e m (by rw [hsign]; rfl), hw.signs entry hentry e m hsign⟩

/-- `SignLeaf`. -/
theorem signLeaf : SignLeaf C := by
  intro A trace h entry hentry signature hanswer
  obtain ⟨w, hw, -, hlog⟩ := logInv_reachable A trace h
  rw [hlog] at hentry
  exact hw.leaf entry hentry signature hanswer

/-- `AdmissibleInvariant`. -/
theorem admissibleInvariant : AdmissibleInvariant C := by
  intro A trace h
  obtain ⟨w, hw, -, hlog⟩ := logInv_reachable A trace h
  rw [hlog]
  exact hw.admissible

end ThresholdLeanXmss.Reduction.StagedRun
