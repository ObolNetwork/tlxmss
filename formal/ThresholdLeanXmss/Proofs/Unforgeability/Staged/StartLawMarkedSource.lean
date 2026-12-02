module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.StartLawMarked

/-!
# Proofs: the marks of a warm cache

A warm cache has a full word at each commitment input and at each top base input at the replayed
root. The cache of the view has no such entry. The replayed root is the bottom root of the view.
So the marks of a warm cache are those of the public start of its view, its seeds and its words.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec

namespace LeanXmssStaged.CappedChain

open XmssSecurity (Concrete.CacheReplay.eval_replayHash_treeNode Concrete.CacheReplay.treeNode
    Concrete.bottomRoot Concrete.bottomRootNode Concrete.honestKeygen Digest Encoding HashInput
    HashOutput HashSpec Randomness TopIndex treeHeight)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability
open DeterministicSigning (Resolves)

/-! ## The words of a warm cache -/

/-- A resolved hash call reads the entry of the cache at its input. -/
theorem resolves_oracleHash_inv {c : QueryCache HashSpec} {x : HashInput} {o : HashOutput}
    (h : Resolves c (HashSig.oracleHash x : OracleComp HashSpec HashOutput) o) : c x = some o := by
  change Resolves c (liftM (HashSpec.query x) >>= Pure.pure) o at h
  obtain ⟨a, hx, hpure⟩ := h.query_inv
  rw [hx, hpure.pure_inv]

/-- A resolved key generation reads a full word at each commitment input. Its commitments are the
first halves of these words. -/
theorem commitments_of_resolves {key : IdealKey} {c : QueryCache HashSpec} {pk : PublicKeyA}
    {st : StateA} (h : Resolves c (keyGenFromIdeal Xmss.Unforgeability.H key) (pk, st)) :
    ∀ e : Fin UInt32.size, ∃ o, c (commitmentInputs key.publicParam key e) = some o ∧
      pk.commitments[e] = Xmss.halfOf 0 (HashSig.ofOutputLanes o) := by
  have hparam := (keyGenFromIdeal_resolves _ _ _ h).2.1
  simp only [keyGenFromIdeal] at h
  obtain ⟨keys, hkeys, h⟩ := h.of_bind
  obtain ⟨ends, -, h⟩ := h.of_bind
  obtain ⟨commitments, hcommitments, h⟩ := h.of_bind
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h.pure_inv
  simp only [Xmss.Internal.keyGenFrom] at hkeys
  obtain ⟨publicParam, -, hkeys⟩ := hkeys.of_bind
  obtain ⟨top, -, hkeys⟩ := hkeys.of_bind
  obtain rfl := hkeys.pure_inv
  change publicParam = key.publicParam at hparam
  subst hparam
  rw [HashSig.ofFnInOrder_eq_map_sequenceFin] at hcommitments
  obtain ⟨words, hwords, rfl⟩ := resolves_of_map hcommitments
  intro e
  have he := Resolves.of_sequenceFin hwords e
  rw [commitment_eq] at he
  obtain ⟨o, ho, hoe⟩ := resolves_of_map he
  refine ⟨o, resolves_oracleHash_inv ho, ?_⟩
  show (Vector.ofFn words)[e] = _
  rw [Fin.getElem_fin, Vector.getElem_ofFn]
  exact hoe

/-- A resolved model key generation with hashed top bases reads a full word at each top base input
at the replayed root. -/
theorem topBase_of_resolves {key : IdealKey} {c : QueryCache HashSpec}
    {r : Digest × (TopIndex → Option (Randomness × Encoding))}
    (h : Resolves c (queriedKeygen key) r) (b : TopIndex) :
    c (topBaseInput key (b, replayRoot key c b)) ≠ none := by
  unfold queriedKeygen Concrete.honestKeygen at h
  obtain ⟨signed, hsigned, -⟩ := h.of_bind
  obtain ⟨root, hroot, h⟩ := (Resolves.of_sequenceFin hsigned b).of_bind
  obtain ⟨base, hbase, -⟩ := h.of_bind
  unfold baseQuery at hbase
  obtain ⟨o, ho, -⟩ := resolves_of_map hbase
  rw [replayRoot_eq hroot]
  intro hnone
  simp only [topBaseInput] at hnone
  rw [resolves_oracleHash_inv ho] at hnone
  cases hnone

/-! ## The view of a warm cache -/

/-- The replayed root of key `b` is the bottom root of the view. -/
theorem replayRoot_eq_bottomRoot {key : IdealKey} {c : QueryCache HashSpec}
    {R : (Digest × (TopIndex → Option (Randomness × Encoding))) × QueryCache HashSpec}
    (hle : R.2 ≤ c) (hres : Resolves R.2 (replayKeygen key c) R.1) (b : TopIndex) :
    replayRoot key c b =
      Concrete.bottomRoot (viewOfRun key R).cache (viewOfRun key R).secretKey b := by
  obtain ⟨hseq, -⟩ := keygen_steps hres
  obtain ⟨root, hroot, -⟩ := (Resolves.of_sequenceFin hseq b).of_bind
  rw [replayRoot_eq (hroot.mono hle)]
  show root = Concrete.CacheReplay.treeNode R.2 (idealParameter key) (idealSecret key) treeHeight
    (Concrete.bottomRootNode b)
  rw [← Concrete.CacheReplay.eval_replayHash_treeNode]
  exact (resolves_eval_replay hroot).symm

/-- The replay of the model key generation reads no input outside the model. -/
theorem replayKeygen_warmExtra_none (key : IdealKey) (c : QueryCache HashSpec) {y : HashInput}
    (hy : WarmExtra key c y) : (replayRun c (replayKeygen key c)).2 y = none := by
  have hbound : (replayKeygen key c).IsQueryBoundP
      (fun u => ¬ KeygenAddressedHashInput (idealParameter key) u) 0 :=
    Concrete.honestKeygen_queryBound_zero_unaddressed (idealParameter key) (idealSecret key)
      (idealTopSecret key) (replayTopBase key c)
  exact replayRun_none_of_queryBound_zero c (replayKeygen key c) _ hbound y
    (not_keygenAddressed_warmExtra key c hy)

/-! ## The side entries -/

/-- Take a cache whose entries off `R` are at two families of inputs, with a word at each input.
Then its side entries off `R` are those words. -/
theorem side_eq_cacheFin {n : Nat} (c R : QueryCache HashSpec) (ci : Fin n → HashInput)
    (ti : TopIndex → HashInput) (hci : Function.Injective ci) (hti : Function.Injective ti)
    (hentries : ∀ y, c y ≠ none → R y ≠ none ∨ (∃ e, y = ci e) ∨ ∃ b, y = ti b)
    (hciNone : ∀ e, R (ci e) = none) (htiNone : ∀ b, R (ti b) = none)
    (hciSome : ∀ e, c (ci e) ≠ none) (htiSome : ∀ b, c (ti b) ≠ none) :
    QueryCache.ofFn (fun u => if (R u).isNone then c u else none) =
      HashSig.cacheFin (HashSig.cacheFin ∅ ci fun e => (c (ci e)).getD 0) ti
        fun b => (c (ti b)).getD 0 := by
  ext u : 1
  rw [QueryCache.ofFn_apply]
  by_cases hT : ∃ b, u = ti b
  · obtain ⟨b, rfl⟩ := hT
    rw [HashSig.cacheFin_apply _ ti hti (fun b => (c (ti b)).getD 0) b, htiNone b]
    obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.mp (htiSome b)
    simp only [Option.isNone_none, ite_true, ho, Option.getD_some]
  · have hT' : ∀ b, u ≠ ti b := fun b h => hT ⟨b, h⟩
    rw [HashSig.cacheFin_apply_of_not_mem (HashSig.cacheFin ∅ ci fun e => (c (ci e)).getD 0)
      ti (fun b => (c (ti b)).getD 0) u hT']
    by_cases hC : ∃ e, u = ci e
    · obtain ⟨e, rfl⟩ := hC
      rw [HashSig.cacheFin_apply ∅ ci hci (fun e => (c (ci e)).getD 0) e, hciNone e]
      obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.mp (hciSome e)
      simp only [Option.isNone_none, ite_true, ho, Option.getD_some]
    · have hC' : ∀ e, u ≠ ci e := fun e h => hC ⟨e, h⟩
      rw [HashSig.cacheFin_apply_of_not_mem ∅ ci (fun e => (c (ci e)).getD 0) u hC']
      cases hR : R u with
      | some o => rfl
      | none =>
          simp only [Option.isNone_none, ite_true]
          by_contra hne
          rcases hentries u hne with h | h | h
          · exact h hR
          · exact hC h
          · exact hT h

/-! ## The marks of a warm cache -/

/-- An input outside the model is a commitment input or a top base input at the replayed root. -/
theorem warmExtra_words {key : IdealKey} {c : QueryCache HashSpec} {y : HashInput}
    (h : WarmExtra key c y) :
    (∃ e, y = commitmentInputs key.publicParam key e) ∨
      ∃ b, y = topBaseInput key (b, replayRoot key c b) := by
  rcases h with ⟨e, rfl⟩ | ⟨b, rfl⟩
  · refine Or.inl ⟨e.toFin, ?_⟩
    have he : UInt32.ofNat e.toFin.val = e := by simp
    simp only [commitmentInputs, he]
  · exact Or.inr ⟨b, rfl⟩

theorem cache_pair_viewOfRun (x : Input) (key : IdealKey)
    (R : (Digest × (TopIndex → Option (Randomness × Encoding))) × QueryCache HashSpec) :
    (x, viewOfRun key R).2.cache = R.2 :=
  rfl

theorem warm_pair (x : Input) (v : View) : (x, v).1.2 = x.2 :=
  rfl

-- The replay is a variable here, so the kernel never runs it.
/-- The marks of a warm cache from the facts of its replay. -/
theorem marks_of_replay (key : IdealKey) (seeds : SeedTable)
    (hseed : key.seed = fun layer e => HashSig.ofDigestLanes (seeds (Layer.isTop layer, e.toFin)))
    (x : Input) (hkey : x.1.2.key = key)
    (R : (Digest × (TopIndex → Option (Randomness × Encoding))) × QueryCache HashSpec)
    (hentries : ∀ y, x.2 y ≠ none → R.2 y ≠ none ∨ WarmExtra key x.2 y)
    (hRle : R.2 ≤ x.2) (hRres : Resolves R.2 (replayKeygen key x.2) R.1)
    (habsent : ∀ y, WarmExtra key x.2 y → R.2 y = none)
    {rcov : Digest × (TopIndex → Option (Randomness × Encoding))}
    (hcov : Resolves x.2 (queriedKeygen key) rcov)
    (hcomm : ∀ e : Fin UInt32.size, ∃ o, x.2 (commitmentInputs key.publicParam key e) = some o ∧
      x.1.1.commitments[e] = Xmss.halfOf 0 (HashSig.ofOutputLanes o)) :
    (viewOfRun key R, sourceMark (x, viewOfRun key R)) =
      markedOf (startOfWords (viewOfRun key R) seeds (topWordsOf key x.2)
        (commitmentWordsOf key x.2)) := by
  have hparam : (startOfWords (viewOfRun key R) seeds (topWordsOf key x.2)
      (commitmentWordsOf key x.2)).key.publicParam = key.publicParam :=
    ofParam_idealParameter key
  have hseed' : (startOfWords (viewOfRun key R) seeds (topWordsOf key x.2)
      (commitmentWordsOf key x.2)).key.seed = key.seed := hseed.symm
  unfold markedOf sourceMark rightMark
  have hside : QueryCache.ofFn (fun u => if ((x, viewOfRun key R).2.cache u).isNone then
      (x, viewOfRun key R).1.2 u else none) =
      (startOfWords (viewOfRun key R) seeds (topWordsOf key x.2)
        (commitmentWordsOf key x.2)).side := by
    rw [cache_pair_viewOfRun, warm_pair]
    have hci : commitmentInputs (startOfWords (viewOfRun key R) seeds (topWordsOf key x.2)
        (commitmentWordsOf key x.2)).key.publicParam (startOfWords (viewOfRun key R) seeds
          (topWordsOf key x.2) (commitmentWordsOf key x.2)).key =
        commitmentInputs key.publicParam key := by
      unfold commitmentInputs
      rw [hparam, hseed']
    have hti : (startOfWords (viewOfRun key R) seeds (topWordsOf key x.2)
        (commitmentWordsOf key x.2)).topBaseInput =
        fun b => topBaseInput key (b, replayRoot key x.2 b) := by
      funext b
      rw [replayRoot_eq_bottomRoot hRle hRres b]
      unfold RightStart.topBaseInput topBaseInput
      rw [hparam, hseed']
      rfl
    -- The words are rewritten too, so the kernel compares no two forms of a `cacheFin`.
    have hcw : (startOfWords (viewOfRun key R) seeds (topWordsOf key x.2)
        (commitmentWordsOf key x.2)).commitmentWords =
        fun e => (x.2 (commitmentInputs key.publicParam key e)).getD 0 := rfl
    have htw : (startOfWords (viewOfRun key R) seeds (topWordsOf key x.2)
        (commitmentWordsOf key x.2)).topWords =
        fun b => (x.2 (topBaseInput key (b, replayRoot key x.2 b))).getD 0 := rfl
    unfold RightStart.side
    rw [hci, hti, hcw, htw]
    refine side_eq_cacheFin x.2 R.2 _ _ (commitmentInputs_injective _ key)
      (fun b b' h => congrArg Prod.fst (topBaseInput_injective key h))
      (fun y hy => (hentries y hy).imp_right warmExtra_words)
      (fun e => habsent _ (Or.inl ⟨_, rfl⟩)) (fun b => habsent _ (Or.inr ⟨b, rfl⟩))
      (fun e => ?_) (fun b => topBase_of_resolves hcov b)
    obtain ⟨o, ho, -⟩ := hcomm e
    rw [ho]
    exact Option.some_ne_none o
  rw [hside]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl)))
  · show x.1.2.key.publicParam = _
    rw [hkey]
    exact hparam.symm
  · show x.1.2.key.seed = _
    rw [hkey]
    exact hseed'.symm
  · show x.1.1.commitments =
      Vector.ofFn fun e => Xmss.halfOf 0 (HashSig.ofOutputLanes (commitmentWordsOf key x.2 e))
    refine Vector.ext fun i hi => ?_
    obtain ⟨o, ho, he⟩ := hcomm ⟨i, hi⟩
    rw [Fin.getElem_fin] at he
    rw [he, Vector.getElem_ofFn]
    show _ = Xmss.halfOf 0 (HashSig.ofOutputLanes
      ((x.2 (commitmentInputs key.publicParam key ⟨i, hi⟩)).getD 0))
    rw [ho, Option.getD_some]

/-- The marks of a warm cache are those of the public start of its view, its seeds and its
words. -/
theorem markedSource_eq (key : IdealKey) (seeds : SeedTable)
    (hseed : key.seed = fun layer e => HashSig.ofDigestLanes (seeds (Layer.isTop layer, e.toFin)))
    (x : Input) (hx : x ∈ support ((simulateQ HashSpec.romImpl WarmKeys).run ∅))
    (hkey : x.1.2.key = key) :
    markedSource x = markedOf (startOfWords (viewOfRun key (replayRun x.2 (replayKeygen key x.2)))
      seeds (topWordsOf key x.2) (commitmentWordsOf key x.2)) := by
  have hentries := warmCache_entries x hx
  obtain ⟨-, -, hgen, -, -, -⟩ := warmKeys_replays x hx
  obtain ⟨rcov, hcov⟩ := warmKeygen_resolves x hx (baseQuery x.1.2.key) fun _ _ h => h
  obtain ⟨rM, hM⟩ := replayKeygen_resolves x hx
  have hcomm := commitments_of_resolves hgen
  rw [hkey] at hentries hcov hM hcomm
  obtain ⟨hR1, hRle, hRres⟩ := replayRun_resolves hM
  unfold markedSource viewOf
  rw [hkey]
  exact marks_of_replay key seeds hseed x hkey _ hentries hRle (by rw [hR1]; exact hRres)
    (fun y hy => replayKeygen_warmExtra_none key x.2 hy) hcov hcomm

/-- The marks of a run of the hash part of `WarmKeys`. -/
theorem markedSource_eq_of_warmRun (key : IdealKey) (seeds : SeedTable)
    (hseed : key.seed = fun layer e => HashSig.ofDigestLanes (seeds (Layer.isTop layer, e.toFin)))
    (hkey : key ∈ support sampleIdealKey) (w : (PublicKeyA × StateA) × QueryCache HashSpec)
    (hw : w ∈ support (warmRun key)) :
    markedSource (wrapKeys w.1, w.2) = markedOf (startOfWords
      (viewOfRun key (replayRun w.2 (replayKeygen key w.2))) seeds (topWordsOf key w.2)
      (commitmentWordsOf key w.2)) := by
  exact markedSource_eq key seeds hseed _
    (warmHash_mem_warmKeys key hkey w (by rw [← warmRun_eq]; exact hw))
    (warmHash_key key w (by rw [← warmRun_eq]; exact hw))

/-- Part 1 of the marked start holds. -/
theorem sourceMarksOfWords : SourceMarksOfWords := fun p starts seeds =>
  markedSource_eq_of_warmRun (keyOf p starts seeds) seeds rfl (keyOf_mem_support p starts seeds)

end LeanXmssStaged.CappedChain
