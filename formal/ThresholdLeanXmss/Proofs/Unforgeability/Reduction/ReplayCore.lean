module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedReplay
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.SourceTrees

/-!
# The replay of the staged signer on the cache of the random oracle

A computation of the staged signer that ran is fixed by the cache (`Resolves`). This file has the
facts on one computation, up to `coldReplay : ColdReplay`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.StagedRun

open OracleComp OracleSpec ENNReal DeterministicSigning
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open LeanXmssStaged (IdealKey Found)
open ThresholdLeanXmss.Tprf

variable {C : Committee}

/-- Bottom tree `b` of the staged signer, built from the ideal key. It reads the secret key only at
`P` and the top tree. -/
def treeComputation (key : IdealKey) (sk : SecretKey) (b : ℕ) : OracleComp HashSpec CachedTree :=
  Internal.cacheTreeWith Unforgeability.H (key.prf Unforgeability.H) sk b (hashTrials Unforgeability.H)

/-- Each successful `find` of `R` is the search of the bound message, fixed by the cache. -/
def FindReplay (w : World C) : Prop :=
  ∀ e found, w.r.finds e = some (some found) → ∃ m, w.r.bound e = some m ∧ w.signer.bound e = some m ∧
    Resolves w.cache (LeanXmssStaged.search Unforgeability.H w.signer e m) (some found)

end ThresholdLeanXmss.Reduction.StagedRun

namespace ThresholdLeanXmss.Reduction.ReplayFacts

open OracleComp OracleSpec DeterministicSigning
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open LeanXmssStaged (IdealKey Found StateA AnswerA answerA search signSearch signFrom
  signWithTrials_eq_signFrom search_eq_signSearch_oracle)
open LeanXmssStaged.CappedChain (KeptResolve treeReply cacheTreeWith_congr)
open ThresholdLeanXmss.Tprf ThresholdLeanXmss.Reduction.StagedRun

/-! ## The reference computations -/

/-- The answer of the staged signer to `tree` that `R` keeps with its sampled rows. -/
def savedAnswer (kept : Tsig.BottomTree × Digest) : AnswerA :=
  .tree ⟨Vector.ofFn fun k => (kept.1.cpk[k]).map (·.2.2), kept.1.root, kept.1.topSignature, kept.2⟩

/-- The chain values of bottom key `e` at the digits of a codeword, from the ideal key. -/
def chainVector (key : IdealKey) (e : LeafIndex) (d : Vector (Fin CHAIN_LENGTH) V) :
    OracleComp HashSpec (Vector Digest V) := do
  let starts ← chainStarts key.publicParam (key.prf Unforgeability.H) .bottom (UInt32.ofNat e.toNat)
  HashSig.ofFnInOrder V fun i =>
    chain Unforgeability.H key.publicParam .bottom (UInt32.ofNat e.toNat) i 0 d[i] (by simp) starts[i]

/-- The signer from a key with `P`, the top tree `T` and no kept tree. It reads no cache of
trees. -/
def cold (k : IdealKey) (P : PublicParam) (T : Merkle.Built Digest) (e : LeafIndex) (m : Message) :
    OracleComp HashSpec (Except XmssError Signature) :=
  Prod.fst <$> Internal.signWithTrials Unforgeability.H (k.prf Unforgeability.H) ⟨⟨0, 0, 0, 0⟩, P, T, []⟩ e m
    (hashTrials Unforgeability.H)

/-- A run of the signer from a key with replayed kept trees fixes the result of `cold` in the cache
after it. -/
def ColdReplay : Prop :=
  ∀ (k : IdealKey) (sk : SecretKey) (c : HashSpec.QueryCache) (e : LeafIndex) (m : Message)
    (z : (Except XmssError Signature × SecretKey) × HashSpec.QueryCache), KeptResolve c k sk →
    z ∈ support ((simulateQ HashSpec.randomOracle
      (Internal.signWithTrials Unforgeability.H (k.prf Unforgeability.H) sk e m (hashTrials Unforgeability.H))).run c) →
    Resolves z.2 (cold k sk.publicParam sk.top e m) z.1.1

/-! ## Facts on one computation -/

theorem keptResolve_mono {c c' : HashSpec.QueryCache} {key : IdealKey} {sk : SecretKey}
    (h : KeptResolve c key sk) (hle : c ≤ c') : KeptResolve c' key sk :=
  fun t ht => (h t ht).mono hle

/-- The build of a bottom tree reads only `P` and the top tree of the secret key. -/
theorem treeComputation_congr (key : IdealKey) {sk sk' : SecretKey} (b : ℕ)
    (hparam : sk'.publicParam = sk.publicParam) (htop : sk'.top = sk.top) :
    treeComputation key sk' b = treeComputation key sk b :=
  cacheTreeWith_congr _ sk sk' b hparam htop

/-- The search of `find` reads only the ideal key. -/
theorem search_congr {st st' : StateA} (hkey : st'.key = st.key) (e : LeafIndex) (m : Message) :
    search Unforgeability.H st' e m = search Unforgeability.H st e m := by
  simp only [search, hkey]

theorem bottomTree_eq_treeOf (e : LeafIndex) : bottomTree e = (Tsig.treeOf e).val := rfl

/-- A fixed search with the result `(r, d)` and a fixed tree with a top signature give a fixed
`sign` with the randomizer `r` and the chain values at `d`. -/
theorem sign_of_find {c : HashSpec.QueryCache} {st : StateA} {e : LeafIndex} {m : Message}
    {r : Randomizer} {d : Vector (Fin CHAIN_LENGTH) V} {t₀ : CachedTree} {top : LayerSignature}
    (hparam : st.secretKey.publicParam = st.key.publicParam) (hkept : KeptResolve c st.key st.secretKey)
    (hsearch : Resolves c (search Unforgeability.H st e m) (some (r, d)))
    (htree : Resolves c (treeComputation st.key st.secretKey (Tsig.treeOf e).val) t₀) (htop : t₀.top = .ok top)
    {out : Except XmssError Signature × SecretKey}
    (hout : Resolves c (Internal.signWithTrials Unforgeability.H (st.key.prf Unforgeability.H) st.secretKey e m
      (hashTrials Unforgeability.H)) out) :
    ∃ σ, out.1 = .ok σ ∧ σ.bottom.randomizer = r ∧
      Resolves c (chainVector st.key e d) σ.bottom.chainValues := by
  rw [signWithTrials_eq_signFrom] at hout
  obtain ⟨found, hfound, hout⟩ := hout.of_bind
  rw [← search_eq_signSearch_oracle st hparam] at hfound
  obtain rfl := hsearch.unique hfound
  simp only [signFrom] at hout
  obtain ⟨starts, hstarts, hout⟩ := hout.of_bind
  obtain ⟨values, hvalues, hout⟩ := hout.of_bind
  obtain ⟨⟨t, sk'⟩, hfetch, hout⟩ := hout.of_bind
  obtain ⟨-, -, -, hbuilt⟩ := hkept.fetch _ _ hfetch
  rw [bottomTree_eq_treeOf] at hbuilt
  obtain rfl := htree.unique hbuilt
  simp only [htop] at hout
  rw [← hout.pure_inv]
  refine ⟨_, rfl, rfl, ?_⟩
  rw [hparam] at hstarts hvalues
  exact hstarts.bind hvalues

/-- The key of `cold`, with the `P` and the top tree of `sk` and no kept tree. -/
def coldKey (sk : SecretKey) : SecretKey := ⟨⟨0, 0, 0, 0⟩, sk.publicParam, sk.top, []⟩

/-- A fixed `sign` from a key with replayed kept trees fixes `cold` with its result. -/
theorem cold_of_resolves {c : HashSpec.QueryCache} {k : IdealKey} {sk : SecretKey} {e : LeafIndex}
    {m : Message} {out : Except XmssError Signature × SecretKey} (hkept : KeptResolve c k sk)
    (hout : Resolves c (Internal.signWithTrials Unforgeability.H (k.prf Unforgeability.H) sk e m
      (hashTrials Unforgeability.H)) out) :
    Resolves c (cold k sk.publicParam sk.top e m) out.1 := by
  have h₀ := signWithTrials_eq_signFrom Unforgeability.H (⟨k, sk, fun _ => none⟩ : StateA) e m
  have h₁ := signWithTrials_eq_signFrom Unforgeability.H (⟨k, coldKey sk, fun _ => none⟩ : StateA) e m
  dsimp only at h₀ h₁
  rw [h₀] at hout
  unfold cold
  change Resolves c (Prod.fst <$> Internal.signWithTrials Unforgeability.H (k.prf Unforgeability.H) (coldKey sk) e m
    (hashTrials Unforgeability.H)) out.1
  rw [h₁]
  obtain ⟨found, hfound, hout⟩ := hout.of_bind
  suffices h : ∃ sk', Resolves c (signFrom Unforgeability.H (⟨k, coldKey sk, fun _ => none⟩ : StateA) e found)
      (out.1, sk') by
    obtain ⟨sk', h⟩ := h
    exact (hfound.bind h).map Prod.fst
  rcases found with _ | ⟨r, x⟩
  · simp only [signFrom] at hout ⊢
    rw [← hout.pure_inv]
    exact ⟨_, .pure _⟩
  · simp only [signFrom] at hout ⊢
    obtain ⟨starts, hstarts, hout⟩ := hout.of_bind
    obtain ⟨values, hvalues, hout⟩ := hout.of_bind
    obtain ⟨⟨t, sk'⟩, hfetch, hout⟩ := hout.of_bind
    obtain ⟨-, -, -, hbuilt⟩ := hkept.fetch _ _ hfetch
    have hcold : Resolves c (Internal.fetchTreeWith Unforgeability.H (k.prf Unforgeability.H) (coldKey sk)
        (bottomTree e) (hashTrials Unforgeability.H))
        (t, { coldKey sk with cache := (t :: (coldKey sk).cache).take MAX_CACHED_BOTTOM_TREES }) := by
      have hbuilt' : Resolves c (Internal.cacheTreeWith Unforgeability.H (k.prf Unforgeability.H) (coldKey sk)
          (bottomTree e) (hashTrials Unforgeability.H)) t := by
        rw [cacheTreeWith_congr _ sk (coldKey sk) _ rfl rfl]
        exact hbuilt
      simp only [Internal.fetchTreeWith, coldKey, List.find?_nil]
      exact hbuilt'.bind (.pure _)
    refine ⟨{ coldKey sk with cache := (t :: (coldKey sk).cache).take MAX_CACHED_BOTTOM_TREES },
      hstarts.bind (hvalues.bind (hcold.bind ?_))⟩
    dsimp only
    rcases htop : t.top with err | top <;> simp only [htop] at hout ⊢ <;> rw [← hout.pure_inv] <;> exact .pure _

/-- `ColdReplay` holds. -/
theorem coldReplay : ColdReplay := by
  intro k sk c e m z hkept hz
  exact cold_of_resolves (keptResolve_mono hkept (cache_le_of_run _ c z hz)) (resolves_of_run _ c z hz)

end ThresholdLeanXmss.Reduction.ReplayFacts
