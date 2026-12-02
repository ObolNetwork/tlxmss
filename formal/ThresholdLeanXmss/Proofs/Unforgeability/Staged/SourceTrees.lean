module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.SourceReplay

/-!
# Proofs: each request of the eager signer keeps the source relation

A replay of a log keeps the ideal key, `P` and the top tree of the state.
The cache replays the build of each kept tree, so a rebuilt tree is the kept tree.
So each `tree` has one reply after each request, and `SourceStep` holds.
-/

@[expose] public section

open OracleComp OracleSpec

namespace LeanXmssStaged.CappedChain

open XmssSecurity (HashSpec)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability
open DeterministicSigning (Resolves)

/-! ## The fetch of a tree -/

/-- The build of a tree reads only `P` and the top tree of the secret key. -/
theorem cacheTreeWith_congr (prf : Xmss.SeedPrf (OracleComp HashSpec)) (sk sk' : Xmss.SecretKey)
    (b : Nat) (hparam : sk'.publicParam = sk.publicParam) (htop : sk'.top = sk.top) :
    Xmss.Internal.cacheTreeWith Xmss.Unforgeability.H prf sk' b =
      Xmss.Internal.cacheTreeWith Xmss.Unforgeability.H prf sk b := by
  simp only [Xmss.Internal.cacheTreeWith, Xmss.Internal.signRootWith, hparam, htop]

/-- A built tree has the index of its build. -/
theorem cacheTreeWith_resolves_index (c : QueryCache HashSpec)
    (prf : Xmss.SeedPrf (OracleComp HashSpec)) (sk : Xmss.SecretKey) (b : Nat)
    (t : Xmss.CachedTree)
    (h : Resolves c (Xmss.Internal.cacheTreeWith Xmss.Unforgeability.H prf sk b) t) :
    t.index = b := by
  simp only [Xmss.Internal.cacheTreeWith] at h
  obtain ⟨tree, -, h⟩ := h.of_bind
  obtain ⟨top, -, h⟩ := h.of_bind
  rw [← h.pure_inv]

/-- A replay of a fetch keeps `P` and the top tree.

Each kept tree after it was kept before or is the fetched tree.
The fetched tree was kept with its index, or the cache replays its build. -/
theorem fetchTreeWith_resolves (c : QueryCache HashSpec)
    (prf : Xmss.SeedPrf (OracleComp HashSpec)) (sk : Xmss.SecretKey) (b : Nat)
    (result : Xmss.CachedTree × Xmss.SecretKey)
    (h : Resolves c (Xmss.Internal.fetchTreeWith Xmss.Unforgeability.H prf sk b) result) :
    result.2.publicParam = sk.publicParam ∧ result.2.top = sk.top ∧
      (∀ t ∈ result.2.cache, t ∈ sk.cache ∨ t = result.1) ∧
      (result.1 ∈ sk.cache ∧ result.1.index = b ∨
        Resolves c (Xmss.Internal.cacheTreeWith Xmss.Unforgeability.H prf sk b) result.1) := by
  unfold Xmss.Internal.fetchTreeWith at h
  split at h
  · rename_i t hfind
    have hresult := h.pure_inv
    subst hresult
    refine ⟨rfl, rfl, fun x hx => ?_, Or.inl ⟨List.mem_of_find?_eq_some hfind, ?_⟩⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inr rfl
      · exact Or.inl (List.mem_filter.mp hx).1
    · simpa using List.find?_some hfind
  · obtain ⟨t, ht, h⟩ := h.of_bind
    have hresult := h.pure_inv
    subst hresult
    refine ⟨rfl, rfl, fun x hx => ?_, Or.inr ht⟩
    rcases List.mem_cons.mp (List.mem_of_mem_take hx) with rfl | hx
    · exact Or.inr rfl
    · exact Or.inl hx

/-- The cache replays the build of each kept tree of a secret key. -/
def KeptResolve (c : QueryCache HashSpec) (key : IdealKey) (sk : Xmss.SecretKey) : Prop :=
  ∀ t ∈ sk.cache, Resolves c (Xmss.Internal.cacheTreeWith Xmss.Unforgeability.H
    (key.prf Xmss.Unforgeability.H) sk t.index) t

/-- A replay of a fetch keeps the replay of the kept trees, and the cache replays the build of the
fetched tree. -/
theorem KeptResolve.fetch {c : QueryCache HashSpec} {key : IdealKey} {sk : Xmss.SecretKey}
    (hkept : KeptResolve c key sk) (b : Nat) (result : Xmss.CachedTree × Xmss.SecretKey)
    (h : Resolves c (Xmss.Internal.fetchTreeWith Xmss.Unforgeability.H
      (key.prf Xmss.Unforgeability.H) sk b) result) :
    result.2.publicParam = sk.publicParam ∧ result.2.top = sk.top ∧
      KeptResolve c key result.2 ∧
      Resolves c (Xmss.Internal.cacheTreeWith Xmss.Unforgeability.H
        (key.prf Xmss.Unforgeability.H) sk b) result.1 := by
  obtain ⟨hparam, htop, hmem, hfetched⟩ := fetchTreeWith_resolves c _ sk b result h
  have hbuilt : Resolves c (Xmss.Internal.cacheTreeWith Xmss.Unforgeability.H
      (key.prf Xmss.Unforgeability.H) sk b) result.1 := by
    rcases hfetched with ⟨hmem', hindex⟩ | hbuilt
    · have hkept' := hkept _ hmem'
      rwa [hindex] at hkept'
    · exact hbuilt
  refine ⟨hparam, htop, fun t ht => ?_, hbuilt⟩
  rw [cacheTreeWith_congr _ sk result.2 t.index hparam htop]
  rcases hmem t ht with ht | rfl
  · exact hkept t ht
  · rw [cacheTreeWith_resolves_index c _ _ _ _ hbuilt]
    exact hbuilt

/-! ## The reply of a `tree` from its tree -/

/-- The reply of `tree b` from the tree of the fetch. -/
noncomputable def treeReply (key : IdealKey) (b : Fin (2 ^ Xmss.Constants.LAYER_HEIGHT))
    (tree : Xmss.CachedTree) : OracleComp HashSpec (Option AnswerA) :=
  match tree.top with
  | .error _ => pure none
  | .ok top => do
      let ends ← Xmss.ofFnInOrder (2 ^ Xmss.Constants.LAYER_HEIGHT) fun k =>
        chainEnds Xmss.Unforgeability.H key.publicParam (key.prf Xmss.Unforgeability.H) .bottom
          (bottomKey b k)
      pure (some (.tree ⟨ends, tree.tree.value, top, key.seed .top (UInt32.ofNat b.val)⟩))

/-- A `tree` is the fetch, then the reply from the fetched tree. -/
theorem answerA_tree_eq (st : StateA) (b : Fin (2 ^ Xmss.Constants.LAYER_HEIGHT)) :
    answerA Xmss.Unforgeability.H st (.tree b) =
      Xmss.Internal.fetchTreeWith Xmss.Unforgeability.H (st.key.prf Xmss.Unforgeability.H)
        st.secretKey b.val >>= fun fetched =>
      treeReply st.key b fetched.1 >>= fun reply =>
      pure (reply, { st with secretKey := fetched.2 }) := by
  simp only [answerA, treeReply]
  refine bind_congr fun fetched => ?_
  obtain ⟨tree, secretKey⟩ := fetched
  cases tree.top <;> simp

/-- With the kept trees replayed, a replay of a `tree` replays the build of its tree and its
reply. -/
theorem tree_resolves_build {c : QueryCache HashSpec} {st : StateA}
    (hkept : KeptResolve c st.key st.secretKey) (b : Fin (2 ^ Xmss.Constants.LAYER_HEIGHT))
    (a : Option AnswerA) (t : StateA)
    (h : Resolves c (answerA Xmss.Unforgeability.H st (.tree b)) (a, t)) :
    ∃ tree, Resolves c (Xmss.Internal.cacheTreeWith Xmss.Unforgeability.H
        (st.key.prf Xmss.Unforgeability.H) st.secretKey b.val) tree ∧
      Resolves c (treeReply st.key b tree) a := by
  rw [answerA_tree_eq] at h
  obtain ⟨fetched, hfetched, h⟩ := h.of_bind
  obtain ⟨reply, hreply, h⟩ := h.of_bind
  obtain ⟨rfl, -⟩ := Prod.mk.inj h.pure_inv
  exact ⟨fetched.1, (hkept.fetch b.val fetched hfetched).2.2.2, hreply⟩

/-- With the kept trees replayed, a replay of the build of a tree and of its reply replays the
`tree`. -/
theorem tree_resolves_of_build {c : QueryCache HashSpec} {st : StateA}
    (hkept : KeptResolve c st.key st.secretKey) (b : Fin (2 ^ Xmss.Constants.LAYER_HEIGHT))
    (a : Option AnswerA) (tree : Xmss.CachedTree)
    (hbuild : Resolves c (Xmss.Internal.cacheTreeWith Xmss.Unforgeability.H
      (st.key.prf Xmss.Unforgeability.H) st.secretKey b.val) tree)
    (hreply : Resolves c (treeReply st.key b tree) a) :
    ∃ t, Resolves c (answerA Xmss.Unforgeability.H st (.tree b)) (a, t) := by
  have hfetch : ∃ sk, Resolves c (Xmss.Internal.fetchTreeWith Xmss.Unforgeability.H
      (st.key.prf Xmss.Unforgeability.H) st.secretKey b.val) (tree, sk) := by
    unfold Xmss.Internal.fetchTreeWith
    split
    · rename_i kept hfind
      have hindex : kept.index = b.val := by simpa using List.find?_some hfind
      have hkept' := hkept kept (List.mem_of_find?_eq_some hfind)
      rw [hindex] at hkept'
      obtain rfl := hkept'.unique hbuild
      exact ⟨_, .pure _⟩
    · exact ⟨_, hbuild.bind (.pure _)⟩
  obtain ⟨sk, hsk⟩ := hfetch
  rw [answerA_tree_eq]
  exact ⟨_, hsk.bind (hreply.bind (.pure _))⟩

/-- A `tree` has one reply at each state of one key, with the kept trees replayed. -/
theorem tree_resolves_transfer {c c' : QueryCache HashSpec} {st st' : StateA} (hle : c ≤ c')
    (hkey : st'.key = st.key) (hparam : st'.secretKey.publicParam = st.secretKey.publicParam)
    (htop : st'.secretKey.top = st.secretKey.top) (hkept : KeptResolve c st.key st.secretKey)
    (hkept' : KeptResolve c' st'.key st'.secretKey) (b : Fin (2 ^ Xmss.Constants.LAYER_HEIGHT))
    (a : Option AnswerA) (t : StateA)
    (h : Resolves c (answerA Xmss.Unforgeability.H st (.tree b)) (a, t)) :
    ∃ t', Resolves c' (answerA Xmss.Unforgeability.H st' (.tree b)) (a, t') := by
  obtain ⟨tree, hbuild, hreply⟩ := tree_resolves_build hkept b a t h
  refine tree_resolves_of_build hkept' b a tree ?_ ?_
  · rw [hkey, cacheTreeWith_congr _ st.secretKey st'.secretKey b.val hparam htop]
    exact hbuild.mono hle
  · rw [hkey]
    exact hreply.mono hle

/-! ## The states of one key -/

/-- A state of the key of `initial`.

It has the ideal key, `P` and the top tree of `initial`.
The cache replays the build of each kept tree. -/
def KeyFamily (c : QueryCache HashSpec) (initial st : StateA) : Prop :=
  st.key = initial.key ∧ st.secretKey.publicParam = initial.secretKey.publicParam ∧
    st.secretKey.top = initial.secretKey.top ∧ KeptResolve c st.key st.secretKey

/-- A replay of the signer after its search keeps `P`, the top tree and the replay of the kept
trees. -/
theorem KeptResolve.afterSearch {c : QueryCache HashSpec} {st : StateA}
    (hkept : KeptResolve c st.key st.secretKey) (e : Xmss.LeafIndex) (found : Option Found)
    (signed : Except Xmss.XmssError Xmss.Signature × Xmss.SecretKey)
    (h : Resolves c (signFrom Xmss.Unforgeability.H st e found) signed) :
    signed.2.publicParam = st.secretKey.publicParam ∧ signed.2.top = st.secretKey.top ∧
      KeptResolve c st.key signed.2 := by
  rcases found with _ | ⟨randomizer, x⟩
  · simp only [signFrom] at h
    rw [← h.pure_inv]
    exact ⟨rfl, rfl, hkept⟩
  · simp only [signFrom] at h
    obtain ⟨starts, -, h⟩ := h.of_bind
    obtain ⟨chainValues, -, h⟩ := h.of_bind
    obtain ⟨⟨t, secretKey⟩, hfetched, h⟩ := h.of_bind
    obtain ⟨hparam, htop, hkept', -⟩ := hkept.fetch _ _ hfetched
    have hsigned : signed.2 = secretKey := by
      split at h <;> rw [← h.pure_inv]
    rw [hsigned]
    exact ⟨hparam, htop, hkept'⟩

/-- A replay of a request keeps the state in the family of its key. -/
theorem KeyFamily.step {c : QueryCache HashSpec} {initial st : StateA}
    (hfamily : KeyFamily c initial st) (q : RequestA) (a : Option AnswerA) (u : StateA)
    (h : Resolves c (answerA Xmss.Unforgeability.H st q) (a, u)) : KeyFamily c initial u := by
  obtain ⟨hkey, hparam, htop, hkept⟩ := hfamily
  cases q with
  | tree b =>
      rw [answerA_tree_eq] at h
      obtain ⟨fetched, hfetched, h⟩ := h.of_bind
      obtain ⟨reply, -, h⟩ := h.of_bind
      obtain ⟨-, rfl⟩ := Prod.mk.inj h.pure_inv
      obtain ⟨hparam', htop', hkept', -⟩ := hkept.fetch b.val fetched hfetched
      exact ⟨hkey, hparam'.trans hparam, htop'.trans htop, hkept'⟩
  | opening e m =>
      simp only [answerA] at h
      split at h
      · obtain ⟨-, rfl⟩ := Prod.mk.inj h.pure_inv
        exact ⟨hkey, hparam, htop, hkept⟩
      · obtain ⟨-, rfl⟩ := Prod.mk.inj h.pure_inv
        exact ⟨hkey, hparam, htop, hkept⟩
  | find e m =>
      simp only [answerA] at h
      split at h
      · obtain ⟨-, rfl⟩ := Prod.mk.inj h.pure_inv
        exact ⟨hkey, hparam, htop, hkept⟩
      · obtain ⟨found, -, h⟩ := h.of_bind
        obtain ⟨-, rfl⟩ := Prod.mk.inj h.pure_inv
        exact ⟨hkey, hparam, htop, hkept⟩
  | sign e m =>
      simp only [answerA] at h
      split at h
      · obtain ⟨-, rfl⟩ := Prod.mk.inj h.pure_inv
        exact ⟨hkey, hparam, htop, hkept⟩
      · rw [signWithTrials_eq_signFrom] at h
        obtain ⟨⟨result, secretKey⟩, hsigned, h⟩ := h.of_bind
        obtain ⟨found, -, hsigned⟩ := hsigned.of_bind
        obtain ⟨-, rfl⟩ := Prod.mk.inj h.pure_inv
        obtain ⟨hparam', htop', hkept'⟩ := hkept.afterSearch e found _ hsigned
        exact ⟨hkey, hparam'.trans hparam, htop'.trans htop, hkept'⟩

/-- A replay of a log keeps the state in the family of its key. -/
theorem RefPrefix.keyFamily {c : QueryCache HashSpec} {s t : StateA} {l : SLog}
    (h : RefPrefix c s l t) (hs : KeyFamily c s s) : KeyFamily c s t := by
  induction h with
  | nil => exact hs
  | snoc _ hstep ih => exact ih.step _ _ _ hstep

/-! ## Each request keeps the source relation -/

/-- A request that replays `answerA` keeps the source relation, when the cache after it replays
the kept result of each binding. -/
theorem SourceAt.after {v : View} {pk : PublicKeyA} {initial st : StateE}
    {c : QueryCache HashSpec} {l : SLog} (hs : SourceAt v pk initial st c l) {q : RequestA}
    {x : (Option AnswerA × StateE) × QueryCache HashSpec} (hle' : c ≤ x.2)
    (hreply : Resolves x.2 (answerA Xmss.Unforgeability.H st.toStateA q) (x.1.1, x.1.2.toStateA))
    (hbound' : ∀ e m, x.1.2.bound e = some m →
      Resolves x.2 (search Xmss.Unforgeability.H st.toStateA e m) (x.1.2.found e)) :
    SourceAt v pk initial x.1.2 x.2 (l ++ [⟨q, x.1.1⟩]) := by
  obtain ⟨hpublic, hle, hkey, hparam, hview, hgen, hstarts, hprefix, -, htree⟩ := hs
  obtain ⟨-, hinitialParam, -, hinitialCache⟩ := keyGenFromIdeal_resolves _ _ _ hgen
  have hstart : ∀ c' : QueryCache HashSpec, KeyFamily c' initial.toStateA initial.toStateA :=
    fun c' => ⟨rfl, rfl, rfl, fun t ht => by
      rw [show initial.secretKey.cache = [] from hinitialCache] at ht
      cases ht⟩
  obtain ⟨-, hparamFamily, htopFamily, hkept⟩ := hprefix.keyFamily (hstart c)
  have hprefix' : RefPrefix x.2 initial.toStateA (l ++ [⟨q, x.1.1⟩]) x.1.2.toStateA :=
    .snoc (hprefix.mono hle') hreply
  obtain ⟨hkey', hparam', htop', hkept'⟩ := hprefix'.keyFamily (hstart x.2)
  have hkeyEq : x.1.2.key = st.key := hkey'.trans hkey.symm
  refine ⟨hpublic, hle.trans hle', hkey', ?_, hview, hgen.mono hle', hstarts, hprefix',
    fun e m hb => ?_, fun b => ?_⟩
  · rw [hparam', hkey']
    exact hinitialParam
  · have hsearch : search Xmss.Unforgeability.H x.1.2.toStateA e m =
        search Xmss.Unforgeability.H st.toStateA e m := by
      simp only [search, hkeyEq]
    rw [hsearch]
    exact hbound' e m hb
  · obtain ⟨a, t, ha, hmatch⟩ := htree b
    obtain ⟨t', ht'⟩ := tree_resolves_transfer hle' hkeyEq (hparam'.trans hparamFamily.symm)
      (htop'.trans htopFamily.symm) hkept hkept' b a t ha
    exact ⟨a, t', ht', by rw [hkeyEq]; exact hmatch⟩

/-- A `tree` of the eager signer replays `answerA` and keeps the source relation. -/
theorem sourceStepAt_tree (b : Fin (2 ^ Xmss.Constants.LAYER_HEIGHT)) :
    SourceStepAt schemeEager.sign (.tree b) := by
  intro v pk initial st c l hs x hx
  obtain ⟨hle', hfound, hreply, -⟩ := schemeEager_tree_replays st c b x hx
  have hboundEq : x.1.2.bound = st.bound := by
    have h := hreply
    rw [answerA_tree_eq] at h
    obtain ⟨fetched, -, h⟩ := h.of_bind
    obtain ⟨reply, -, h⟩ := h.of_bind
    exact (congrArg (fun r => r.2.bound) h.pure_inv).symm
  refine ⟨hreply, hs.after hle' hreply fun e m hb => ?_⟩
  rw [hfound]
  rw [hboundEq] at hb
  exact (hs.2.2.2.2.2.2.2.2.1 e m hb).mono hle'

/-- A `sign` of the eager signer replays `answerA` and keeps the source relation. -/
theorem sourceStepAt_sign (e : Xmss.LeafIndex) (m : Xmss.Message) :
    SourceStepAt schemeEager.sign (.sign e m) := by
  intro v pk initial st c l hs x hx
  obtain ⟨hle', hreply, hbound'⟩ :=
    schemeEager_sign_replays st c hs.2.2.2.1 hs.2.2.2.2.2.2.2.2.1 e m x hx
  exact ⟨hreply, hs.after hle' hreply hbound'⟩

/-- An `opening` of the eager signer replays `answerA` and keeps the source relation. -/
theorem sourceStepAt_opening (e : Xmss.LeafIndex) (m : Xmss.Message) :
    SourceStepAt schemeEager.sign (.opening e m) := by
  intro v pk initial st c l hs x hx
  obtain ⟨hle', hreply, hbound'⟩ :=
    schemeEager_opening_replays st c hs.2.2.2.2.2.2.2.2.1 e m x hx
  exact ⟨hreply, hs.after hle' hreply hbound'⟩

/-- A `find` of the eager signer replays `answerA` and keeps the source relation. -/
theorem sourceStepAt_find (e : Xmss.LeafIndex) (m : Xmss.Message) :
    SourceStepAt schemeEager.sign (.find e m) := by
  intro v pk initial st c l hs x hx
  obtain ⟨hle', hreply, hbound'⟩ :=
    schemeEager_find_replays st c hs.2.2.2.2.2.2.2.2.1 e m x hx
  exact ⟨hreply, hs.after hle' hreply hbound'⟩

/-- A `tree` at a source state draws nothing, and its reply is the reply of the view. -/
theorem SourceAt.tree_run {v : View} {pk : PublicKeyA} {initial st : StateE}
    {c : QueryCache HashSpec} {l : SLog} (hs : SourceAt v pk initial st c l)
    (b : Fin (2 ^ Xmss.Constants.LAYER_HEIGHT))
    (x : (Option AnswerA × StateE) × QueryCache HashSpec)
    (hx : x ∈ support ((simulateQ HashSpec.romImpl (schemeEager.sign st (.tree b))).run c)) :
    x.2 = c ∧ TreeReplyMatches st.key v b x.1.1 := by
  obtain ⟨a, t, ha, hmatch⟩ := hs.2.2.2.2.2.2.2.2.2 b
  obtain ⟨-, -, hreply, hcache⟩ := schemeEager_tree_replays st c b x hx
  have hsame := hcache _ ha
  rw [hsame] at hreply
  obtain ⟨rfl, -⟩ := Prod.mk.inj (ha.unique hreply)
  exact ⟨hsame, hmatch⟩

/-- `SourceStep` holds. Each request of the eager signer replays `answerA` and keeps the source
relation. -/
theorem sourceStep : SourceStep := fun q =>
  match q with
  | .tree b => sourceStepAt_tree b
  | .opening e m => sourceStepAt_opening e m
  | .find e m => sourceStepAt_find e m
  | .sign e m => sourceStepAt_sign e m

end LeanXmssStaged.CappedChain
