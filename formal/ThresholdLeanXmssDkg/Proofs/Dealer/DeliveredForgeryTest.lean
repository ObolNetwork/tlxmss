module

public import ThresholdLeanXmssDkg.Proofs.Dealer.DeliveredKeep

/-!
# The main and the test of the dealer against the forger

The test of the dealer accepts at most as often as the check of the forgery game on the mapped log,
after the two mains, from each world with the invariant of the hybrid (`dealerMain_test_le_flat`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {C : Committee} {E : Type}

/-- Two continuations with an ordered law of an event after each reachable result give the order
after a computation. -/
private theorem prEvent_law_bind_le_support {α β : Type}
    (oa : OracleComp (unifSpec + StreamWorld HashSpec C) α)
    (f g : α → OracleComp (unifSpec + StreamWorld HashSpec C) β) (w : World HashSpec C)
    (q : β → Prop)
    (h : ∀ p ∈ support ((simulateQ worldImpl oa).run w),
      Pr{let z ← law (f p.1) p.2}[q z] ≤ Pr{let z ← law (g p.1) p.2}[q z]) :
    Pr{let z ← law (oa >>= f) w}[q z] ≤ Pr{let z ← law (oa >>= g) w}[q z] := by
  rw [law_bind', law_bind', prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
  refine tsum_le_tsum fun p => ?_
  by_cases hp : p ∈ support ((simulateQ worldImpl oa).run w)
  · gcongr
    exact h p hp
  · rw [prEvent_eq_zero_of_not_mem_support _ hp, zero_mul, zero_mul]

/-- The hidden keys of consistent keys are consistent. -/
private theorem seedsDiffer_hiddenKeys (D : Coalition C) (fresh : C.Term → Seed) (pairs : C.Pair → Seed)
    (keys : C.Party → Option (Tsig.Keys C)) (h : seedsDiffer D keys = false) :
    seedsDiffer D (fun i => (keys i).map (ThresholdLeanXmss.Mpc.hiddenKeys D fresh pairs i)) = false := by
  simp only [seedsDiffer, decide_eq_false_iff_not] at h ⊢
  rintro ⟨i, j, ki', kj', hi, hj, hki, hkj, hdiff⟩
  obtain ⟨ki, hsomei, rfl⟩ := Option.map_eq_some_iff.1 hki
  obtain ⟨kj, hsomej, rfl⟩ := Option.map_eq_some_iff.1 hkj
  apply h
  refine ⟨i, j, ki, kj, hi, hj, hsomei, hsomej, ?_⟩
  rcases hdiff with hp | ⟨T, hiT, hjT, hs⟩ | ⟨hij, hpk⟩
  · exact Or.inl (by simpa [ThresholdLeanXmss.Mpc.hiddenKeys, dealtKeys] using hp)
  · by_cases hk : KnownTo D.1 T
    · exact Or.inr (Or.inl ⟨T, hiT, hjT, by simpa [ThresholdLeanXmss.Mpc.hiddenKeys, dealtKeys, hk, hiT, hjT] using hs⟩)
    · exact absurd (by simp [ThresholdLeanXmss.Mpc.hiddenKeys, dealtKeys, hk, hiT, hjT]) hs
  · exact absurd (hiddenKeys_pairKey D fresh pairs ki kj hi hj hij) hpk

/-- The hidden keys are kept by the same operators. -/
private theorem split_hiddenKeys (D : Coalition C) (fresh : C.Term → Seed) (pairs : C.Pair → Seed)
    (keys : C.Party → Option (Tsig.Keys C)) (ok : Bool) :
    split D (committed ok fun i => (keys i).map (ThresholdLeanXmss.Mpc.hiddenKeys D fresh pairs i)) =
      split D (committed ok keys) := by
  cases ok <;> simp [split, committed]

/-- The hidden keys have the public parameters of the keys. -/
theorem committed_hiddenKeys_publicParam (D : Coalition C) (fresh : C.Term → Seed)
    (pairs : C.Pair → Seed) (keys : C.Party → Option (Tsig.Keys C)) (ok : Bool) (i : C.Party) :
    (committed ok (fun i => (keys i).map (ThresholdLeanXmss.Mpc.hiddenKeys D fresh pairs i)) i).map (·.publicParam) =
      (committed ok keys i).map (·.publicParam) := by
  cases ok
  · simp [committed]
  · simp only [committed, ↓reduceIte, Option.map_map]
    exact congrArg (fun f => Option.map f (keys i)) (funext fun _ => rfl)

/-- **The start state of the dealer main is the start state of the flat main** under the map
`forgerStateOf`, after a start of the hybrid. -/
theorem forgerStateOf_dealerStart {σ α : Type} (D : Coalition C) (state : σ)
    (keys : C.Party → Option (Tsig.Keys C)) (ok : Bool) (fresh : C.Term → Seed)
    (pairs : C.Pair → Seed) (aux : α) (hstart : HybridStarts D (state, keys, ok)) :
    forgerStateOf (committed true keys)
        (⟨state, ⟨committed true fun i => (keys i).map (ThresholdLeanXmss.Mpc.hiddenKeys D fresh pairs i), []⟩,
          seedsDiffer D (fun i => (keys i).map (ThresholdLeanXmss.Mpc.hiddenKeys D fresh pairs i)) ||
            split D (committed true fun i => (keys i).map (ThresholdLeanXmss.Mpc.hiddenKeys D fresh pairs i)), aux⟩ :
          CeremonyState C σ α) =
      ceremonySeedState D state keys ok () := by
  obtain ⟨hok, hseeds, hsplit, _⟩ := hstart
  simp only at hok hseeds hsplit
  subst hok
  simp only [forgerStateOf, ceremonySeedState, seedsDiffer_hiddenKeys D fresh pairs keys hseeds,
    split_hiddenKeys, hseeds]

section Test

variable (aes : Aes) (D : Coalition C) [Field E] [Algebra Bit E] (K : Constants C E)
  (circuits : RowCircuits) (settings : Settings) (ceremonies : ℕ)

/-- The dealer hybrid runs `dealerTest` when the operators hold a top tree. -/
theorem run_dealerTestQuery (A : DkgForger HashSpec C E) (top : GenTree) (init : DealerSide C)
    (dealt seeds : C.Term → Seed) (keys : C.Party → Option (Tsig.Keys C)) (forgery : Tsig.Forgery)
    (s : CeremonyState C A.net.State (DealerSide C)) :
    (·.1) <$> (simulateQ (deliveredImpl publicRoles (hiddenHash (romHash C aes) D) circuits settings
      D ceremonies
      (dealerCeremonyParties (hiddenHash (romHash C aes) D) K circuits settings D dealt seeds keys)
      noBaseMonitor.tree (dealerAdversary aes D A top init))
        (query (spec := (unifSpec + StreamWorld HashSpec C) + ((CeremonySpec C +
          (dealerHybridAux aes D top init).spec) + StateSpec (dealerAdversary aes D A top init).net.State))
          (.inr (.inl (.inr (.test forgery)))))).run s =
      match heldTree D s.held.public .top with
      | some _ => dealerTest aes D top s.aux.1 s.aux.2 forgery
      | none => pure false := by
  erw [simulateQ_spec_query]
  change (·.1) <$> (auxRequest publicRoles (dealerHybridAux aes D top init) (.test forgery)).run s = _
  simp only [auxRequest, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift,
    StateT.run_set, StateT.run_pure, map_bind]
  split
  · next _ h =>
    simp only [h, publicRoles, bind_assoc, pure_bind, map_pure]
    erw [bind_map_left]
    exact bind_pure _
  · next h =>
    simp [h, publicRoles]

/-- From each world with the invariant of the hybrid, the test of the dealer after its main
accepts at most as often as the check of the forgery game on the mapped log after the main
of the flat forger. -/
theorem dealerMain_test_le_flat (A : DkgForger HashSpec C E) (top : GenTree)
    (init : DealerSide C) (dealt seeds : C.Term → Seed) (keys held : C.Party → Option (Tsig.Keys C))
    (data : Dealt C) (trees : Fin (2 ^ LAYER_HEIGHT) → Option Tsig.BottomTree)
    (opened : Fin (2 ^ LAYER_HEIGHT) → Digest) (prefixL prefixR : QueryLog (Tsig.OperatorSpec C))
    (reference : Tree → GenTree) (dealer : Tsig.Dealer C)
    (hdata : ∀ tree, data.tree tree = some (reference tree))
    (hparam : ∀ i, (held i).map (·.publicParam) = (keys i).map (·.publicParam))
    (hbottom : ∀ b, data.bottom b = (trees b).map (·, opened b))
    (out : Tsig.PublicOutput) (sk : Tsig.SignerState C) (hsk : sk.dealer = dealer)
    (hout : out.publicKey = ⟨top.root, dealer.publicParam⟩)
    (hprefix : ∀ leafIndex message, Tsig.signersAt prefixR leafIndex message =
      Tsig.signersAt prefixL leafIndex message)
    (oa : OracleComp ((unifSpec + HashSpec) +
      ((CeremonySpec C + (Tsig.OperatorSpec C + TopSessionSpec C)) + StateSpec A.net.State))
        Tsig.Forgery)
    (s : CeremonyState C A.net.State (DealerSide C)) (w : World HashSpec C)
    (hw : DealtGood aes D keys held dealt trees opened prefixL reference s w)
    (hlog : DealtLog dealer prefixL s) :
    Pr{let b ← law ((simulateQ (dealerMainImpl aes D K circuits settings ceremonies A top init dealt
        seeds keys) oa).run s >>= fun z =>
          match heldTree D z.2.held.public .top with
          | some _ => dealerTest aes D top z.2.aux.1 z.2.aux.2 z.1
          | none => pure false) w}[b = true] ≤
      Pr{let b ← law ((simulateQ (flatForgerImpl aes D K circuits settings ceremonies top data seeds
        keys A) oa).run (flatStateOf keys (dealtSideOf (fun b => some (trees b)) prefixL prefixR) s)
          >>= fun y => Tsig.checkForgery (Tsig.scheme C (hiddenHash (romHash C aes) D).toHash) out sk
            (y.1, y.2.2.2)) w}[b = true] := by
  set G := dealtSideOf (fun b => some (trees b)) prefixL prefixR
  set H := (hiddenHash (romHash C aes) D).toHash
  set main := (simulateQ (dealerMainImpl aes D K circuits settings ceremonies A top init dealt
    seeds keys) oa).run s
  have guard : Pr{let b ← law (main >>= fun z =>
        match heldTree D z.2.held.public .top with
        | some _ => dealerTest aes D top z.2.aux.1 z.2.aux.2 z.1
        | none => pure false) w}[b = true] ≤
      Pr{let b ← law (main >>= fun z => dealerTest aes D top z.2.aux.1 z.2.aux.2 z.1) w}[b = true] := by
    refine prEvent_law_bind_le_support main _ _ w _ fun p _ => ?_
    split
    · exact le_rfl
    · simp [law]
  have inv : ∀ w', DealtGood aes D keys held dealt trees opened prefixL reference s w' →
      ∀ p ∈ support ((simulateQ worldImpl main).run w'),
        DealtGood aes D keys held dealt trees opened prefixL reference p.1.2 p.2 ∧
          DealtLog dealer prefixL p.1.2 := by
    intro w' hw' p hp
    exact simulateQ_keep (fun s w => DealtGood aes D keys held dealt trees opened prefixL reference
        s w ∧ DealtLog dealer prefixL s)
      (dealerMainImpl aes D K circuits settings ceremonies A top init dealt seeds keys)
      (fun q s w h p hp => ⟨dealerMainImpl_keeps aes D K circuits settings ceremonies A top init
        dealt seeds keys held trees opened prefixL reference hparam q s w h.1 p hp,
        dealerMainImpl_keeps_log aes D K circuits settings ceremonies A top init dealt seeds keys
          held trees opened prefixL reference dealer q s w h.1 h.2 p hp⟩)
      oa s w' ⟨hw', hlog⟩ p hp
  have test : LawEq (DealtGood aes D keys held dealt trees opened prefixL reference s)
      (main >>= fun z => dealerTest aes D top z.2.aux.1 z.2.aux.2 z.1)
      (main >>= fun z => Tsig.checkForgery (Tsig.scheme C H) out sk (z.1, (G z.2.aux).2)) := by
    refine LawEq.bind_inv_left (good' := fun z w' =>
      DealtGood aes D keys held dealt trees opened prefixL reference z.2 w' ∧
        DealtLog dealer prefixL z.2) (LawEq.refl _ main) inv fun z => ?_
    intro β k w' q hw'
    obtain ⟨good, zlog⟩ := hw'
    obtain ⟨rest, hrest⟩ := zlog.2
    have step := dealerTest_lawEq_checkForgery_dealtSide aes D top z.2.aux.1 (fun b => some (trees b))
      prefixL prefixR rest z.2.aux.1 z.1 out sk (hsk.trans zlog.1.symm) (by rw [hout, zlog.1])
      hprefix
    have hG : (G z.2.aux).2 = (dealtSideOf (fun b => some (trees b)) prefixL prefixR
        (z.2.aux.1, prefixL ++ rest)).2 := by
      rw [hrest]
    rw [hG]
    have hz : z.2.aux.2 = prefixL ++ rest := hrest.symm
    rw [hz]
    exact step β k w' q (good.2.1.treesSettled aes D)
  have hybrid := simulateQ_dealerMainImpl_lawEq_dealtGood aes D K circuits settings ceremonies A top
    init dealt seeds keys held data trees opened prefixL prefixR reference hdata hparam hbottom oa s
  refine guard.trans (le_of_eq ?_)
  have t := test Bool pure w (· = true) hw
  rw [bind_pure, bind_pure] at t
  rw [t]
  have hmap := hybrid Bool (fun y => Tsig.checkForgery (Tsig.scheme C H) out sk (y.1, y.2.2.2)) w
    (· = true) hw
  rw [bind_map_left] at hmap
  exact hmap

/-- The lift of the check of the forgery game is the check on the hidden hash of the dealer. -/
theorem liftStreams_checkForgery (out : Tsig.PublicOutput) (st : Tsig.SignerState C)
    (y : Tsig.Forgery × QueryLog (Tsig.OperatorSpec C)) :
    liftStreams (C := C) (Tsig.checkForgery (Tsig.scheme C (Tsig.romHash C)) out st y) =
      Tsig.checkForgery (Tsig.scheme C (hiddenHash (romHash C aes) D).toHash) out st y := by
  simp only [Dkg.liftStreams, checkForgery_map]
  rfl

/-- Its prefix, the main of the dealer on `dealerMainImpl`, and the test of the dealer when the
held top tree is there. -/
theorem dealerHybridRest_eq (A : DkgForger HashSpec C E)
    (z : A.net.State × (C.Party → Option (Tsig.Keys C)) × Bool) :
    dealerHybridRest aes K circuits settings ceremonies D A z =
      if HybridStarts D z then do
        let (state, keys, _) := z
        let fresh ← liftComp (sampleSeeds (C := C)) (unifSpec + StreamWorld HashSpec C)
        let pairs ← liftComp (samplePairKeys (C := C)) (unifSpec + StreamWorld HashSpec C)
        let dealt : C.Party → Option (Tsig.Keys C) := fun i => (keys i).map (ThresholdLeanXmss.Mpc.hiddenKeys D fresh pairs i)
        let top ← dealerTree (hiddenHash (romHash C aes) D).toHash (gameParam D keys)
          (dealtSeeds D keys fresh) .top
        let corrupt ← ((corruptCoalition (hiddenHash (romHash C aes) D).toHash D).run
          (dealerStartState (gameParam D keys) (dealtSeeds D keys fresh) (dealtPairs D keys pairs)
            top.toTop)).run
        let stD := keysDealerState D (gameParam D keys) (dealtSeeds D keys fresh)
          (dealtPairs D keys pairs) top
        (simulateQ (dealerMainImpl aes D K circuits settings ceremonies A top
          (dealerStateOf stD SignState.init, corrupt.2) (gameSeeds D (committed true dealt))
          (gameSeeds D (committed true keys)) (committed true keys)) A.main).run
          ⟨state, ⟨committed true dealt, []⟩, seedsDiffer D dealt || split D (committed true dealt),
            (dealerStateOf stD SignState.init, corrupt.2)⟩ >>= fun x =>
          match heldTree D x.2.held.public .top with
          | some _ => dealerTest aes D top x.2.aux.1 x.2.aux.2 x.1
          | none => pure false
      else pure false := by
  unfold dealerHybridRest
  split_ifs
  · refine bind_congr fun fresh => bind_congr fun pairs => bind_congr fun top =>
      bind_congr fun corrupt => ?_
    dsimp only
    refine (congrArg (Functor.map Prod.fst) (run_dealerMain aes D K circuits settings ceremonies A
      top _ _ _ _ _)).trans ?_
    refine (map_bind _ _ _).trans (bind_congr fun x => ?_)
    exact run_dealerTestQuery aes D K circuits settings ceremonies A top _ _ _ _ x.1 x.2
  · rfl

/-- A tree request of the tree phase of the forger is the tree answer on the hidden hash of the
dealer, with the tree entry in the log. -/
private theorem run_dealtSide_treeQuery (top : GenTree) (b : Fin (2 ^ LAYER_HEIGHT))
    (p : Tsig.SignerState C × QueryLog (Tsig.OperatorSpec C)) :
    (simulateQ (dealtSide D top) (liftM ((UnivSpec C).query (.inr (.inl (.tree b)))) :
        OracleComp (UnivSpec C) _)).run p =
      (fun x => (x.1, (x.2, p.2 ++ [⟨Tsig.Request.tree b, x.1⟩]))) <$>
        Tsig.answer (hiddenHash (romHash C aes) D).toHash p.1 (.tree b) := by
  simp only [simulateQ_spec_query, dealtSide, streamSideImpl, StateT.run_mk, writerStateImpl,
    dealtOperators, QueryImpl.add_apply_inl, staticOperators, Tsig.operatorOracle, Tsig.scheme,
    WriterT.run_mk, liftStreams_map, Functor.map_map]
  rw [liftStreams_answer aes D]

/-- **The tree phase of the forger** is the tree answers on the hidden hash of the dealer, one for
each bottom tree in order, with the tree entries in the log. -/
theorem simulateQ_dealtSide_treeUniv (top : GenTree) :
    simulateQ (dealtSide D top) (treeUniv (C := C)) =
      (fun trees b => trees.getD b.val none) <$> (List.finRange (2 ^ LAYER_HEIGHT)).mapM fun b =>
        (StateT.mk fun p => (fun x => (x.1, (x.2, p.2 ++ [⟨Tsig.Request.tree b, x.1⟩]))) <$>
          Tsig.answer (hiddenHash (romHash C aes) D).toHash p.1 (.tree b) :
          StateT (Tsig.SignerState C × QueryLog (Tsig.OperatorSpec C))
            (OracleComp (unifSpec + StreamWorld HashSpec C)) (Option (Tsig.BottomTree × Digest))) := by
  unfold treeUniv
  rw [simulateQ_bind, ThresholdLeanXmss.Reduction.MapMonad.mapM_map_monad
    (fun {β} (x : OracleComp (UnivSpec C) β) => simulateQ (dealtSide D top) x)
    (fun b => simulateQ_pure _ b) (fun x f => simulateQ_bind _ x f)]
  have step : (fun b : Fin (2 ^ LAYER_HEIGHT) => simulateQ (dealtSide D top)
      (liftM ((UnivSpec C).query (.inr (.inl (.tree b)))) :
        OracleComp (UnivSpec C) (Option (Tsig.BottomTree × Digest)))) =
      fun b => (StateT.mk fun p => (fun x => (x.1, (x.2, p.2 ++ [⟨Tsig.Request.tree b, x.1⟩]))) <$>
        Tsig.answer (hiddenHash (romHash C aes) D).toHash p.1 (.tree b) :
        StateT (Tsig.SignerState C × QueryLog (Tsig.OperatorSpec C))
          (OracleComp (unifSpec + StreamWorld HashSpec C)) (Option (Tsig.BottomTree × Digest))) :=
    funext fun b => StateT.ext fun p => run_dealtSide_treeQuery aes D top b p
  rw [step, map_eq_bind_pure_comp]
  simp only [simulateQ_pure, Function.comp_def]

/-- A build of a bottom tree stores its result in the cache and changes no other field. -/
private theorem bottomOnce_state (hash : Tsig.Hash C (OracleComp (unifSpec + StreamWorld HashSpec C)))
    (st : Tsig.SignerState C) (b : Fin (2 ^ LAYER_HEIGHT)) (w : World HashSpec C)
    (z : (Option Tsig.BottomTree × Tsig.SignerState C) × World HashSpec C)
    (hz : z ∈ support ((simulateQ worldImpl (Tsig.bottomOnce hash st b)).run w)) :
    z.1.2 = { st with trees := Function.update st.trees b (some z.1.1) } := by
  unfold Tsig.bottomOnce at hz
  split at hz
  · next t ht =>
    rw [out_of_mem_support_pure _ w z hz]
    dsimp only
    rw [← ht, Function.update_eq_self]
  · exact out_of_mem_support_bind _ _
      (fun x => x.2 = { st with trees := Function.update st.trees b (some x.1) })
      (fun c w' z' hz' => by rw [out_of_mem_support_pure _ w' z' hz']) w z hz

/-- A tree answer stores the result of the build in the cache and changes no other field. -/
private theorem answer_tree_state (hash : Tsig.Hash C (OracleComp (unifSpec + StreamWorld HashSpec C)))
    (st : Tsig.SignerState C) (b : Fin (2 ^ LAYER_HEIGHT)) (w : World HashSpec C)
    (z : (Tsig.OperatorSpec C (.tree b) × Tsig.SignerState C) × World HashSpec C)
    (hz : z ∈ support ((simulateQ worldImpl (Tsig.answer hash st (.tree b))).run w)) :
    ∃ tree, z.1.2 = { st with trees := Function.update st.trees b (some tree) } := by
  simp only [Tsig.answer] at hz
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨⟨⟨tree, st'⟩, w'⟩, hy, hz⟩ := hz
  refine ⟨tree, ?_⟩
  rw [← bottomOnce_state hash st b w _ hy]
  cases tree with
  | none => rw [out_of_mem_support_pure _ w' z hz]
  | some t =>
    exact out_of_mem_support_bind _ _ (fun x => x.2 = st') (fun c w'' z' hz' => by
      rw [out_of_mem_support_pure _ w'' z' hz']) w' z hz

/-- An invariant of a `mapM` in a state monad over the stream world, from one step for each
element. -/
private theorem mapM_run_inv {α β σ : Type} (f : α → StateT σ (OracleComp (unifSpec + StreamWorld HashSpec C)) β)
    (Step : α → σ → σ → Prop) (P : List α → σ → σ → Prop) (hnil : ∀ s, P [] s s)
    (hcons : ∀ a L s s' s'', Step a s s' → P L s' s'' → P (a :: L) s s'')
    (hstep : ∀ a s w (z : (β × σ) × World HashSpec C),
      z ∈ support ((simulateQ worldImpl ((f a).run s)).run w) → Step a s z.1.2) :
    ∀ (L : List α) (s : σ) (w : World HashSpec C) (z : (List β × σ) × World HashSpec C),
      z ∈ support ((simulateQ worldImpl ((L.mapM f).run s)).run w) → P L s z.1.2 := by
  intro L
  induction L with
  | nil =>
    intro s w z hz
    simp only [List.mapM_nil, StateT.run_pure, simulateQ_pure, support_pure,
      Set.mem_singleton_iff] at hz
    rw [hz]
    exact hnil s
  | cons a L ih =>
    intro s w z hz
    simp only [List.mapM_cons, StateT.run_bind, simulateQ_bind, mem_support_bind_iff,
      StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨y, hy, y', hy', rfl⟩ := hz
    exact hcons a L s _ _ (hstep a s w y hy) (ih y.1.2 y.2 y' hy')

/-- A list of bottom-tree requests fills the corresponding cache entries and appends only tree
entries to the log. It preserves the dealer, corruptions, bound messages and other cache
entries. -/
private theorem treeAnswers_state (L : List (Fin (2 ^ LAYER_HEIGHT)))
    (p : Tsig.SignerState C × QueryLog (Tsig.OperatorSpec C)) (w : World HashSpec C)
    (z : (List (Option (Tsig.BottomTree × Digest)) ×
      (Tsig.SignerState C × QueryLog (Tsig.OperatorSpec C))) × World HashSpec C)
    (hz : z ∈ support ((simulateQ worldImpl ((L.mapM fun b =>
      (StateT.mk fun p => (fun x => (x.1, (x.2, p.2 ++ [⟨Tsig.Request.tree b, x.1⟩]))) <$>
        Tsig.answer (hiddenHash (romHash C aes) D).toHash p.1 (.tree b) :
        StateT (Tsig.SignerState C × QueryLog (Tsig.OperatorSpec C))
          (OracleComp (unifSpec + StreamWorld HashSpec C)) (Option (Tsig.BottomTree × Digest)))).run
        p)).run w)) :
    z.1.2.1.dealer = p.1.dealer ∧ z.1.2.1.corrupt = p.1.corrupt ∧ z.1.2.1.bound = p.1.bound ∧
      (∀ b ∈ L, (z.1.2.1.trees b).isSome) ∧ (∀ b, b ∉ L → z.1.2.1.trees b = p.1.trees b) ∧
      ∃ entries, z.1.2.2 = p.2 ++ entries ∧ ∀ e ∈ entries, IsTreeEntry e = true := by
  refine mapM_run_inv _
    (fun a (s s' : Tsig.SignerState C × QueryLog (Tsig.OperatorSpec C)) =>
      ∃ x, s'.1 = { s.1 with trees := Function.update s.1.trees a (some x) } ∧
        ∃ e, IsTreeEntry e = true ∧ s'.2 = s.2 ++ [e])
    (fun L (s s' : Tsig.SignerState C × QueryLog (Tsig.OperatorSpec C)) =>
      s'.1.dealer = s.1.dealer ∧ s'.1.corrupt = s.1.corrupt ∧ s'.1.bound = s.1.bound ∧
        (∀ b ∈ L, (s'.1.trees b).isSome) ∧ (∀ b, b ∉ L → s'.1.trees b = s.1.trees b) ∧
        ∃ entries, s'.2 = s.2 ++ entries ∧ ∀ e ∈ entries, IsTreeEntry e = true)
    (fun s => ⟨rfl, rfl, rfl, by simp, fun _ _ => rfl, [], by simp, by simp⟩) ?_ ?_ L p w z hz
  · rintro a L ⟨s1, s2⟩ ⟨t1, t2⟩ ⟨u1, u2⟩ ⟨x, hx, e, he, hlog⟩
      ⟨hdealer, hcorrupt, hbound, hin, hout, entries, hentries, hall⟩
    simp only at hx hlog hdealer hcorrupt hbound hin hout hentries ⊢
    subst hx hlog
    refine ⟨hdealer, hcorrupt, hbound, ?_, ?_, e :: entries, by rw [hentries]; simp, ?_⟩
    · intro b hmem
      by_cases hbL : b ∈ L
      · exact hin b hbL
      · have hba : b = a := by simpa [hbL] using hmem
        subst hba
        rw [hout b hbL]
        simp
    · intro b hmem
      simp only [List.mem_cons, not_or] at hmem
      rw [hout b hmem.2]
      exact Function.update_of_ne hmem.1 _ _
    · intro e' hmem
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | h
      · exact he
      · exact hall e' h
  · intro a s w' y hy
    rw [StateT.run_mk, simulateQ_map, StateT.run_map, support_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨tree, htree⟩ := answer_tree_state _ s.1 a w' x hx
    exact ⟨tree, htree, _, rfl, rfl⟩

include aes in
/-- The dealer, the corruptions and the bound messages stay, each bottom tree is in the cache,
and the log gains only tree entries. -/
private theorem dealtSide_treeUniv_state (top : GenTree)
    (p : Tsig.SignerState C × QueryLog (Tsig.OperatorSpec C)) (w : World HashSpec C) :
    support ((simulateQ worldImpl ((simulateQ (dealtSide D top) (treeUniv (C := C))).run p)).run w) ⊆
      {z | z.1.2.1.dealer = p.1.dealer ∧ z.1.2.1.corrupt = p.1.corrupt ∧
        z.1.2.1.bound = p.1.bound ∧ (∀ b, (z.1.2.1.trees b).isSome) ∧
        ∃ entries, z.1.2.2 = p.2 ++ entries ∧ ∀ e ∈ entries, IsTreeEntry e = true} := by
  rw [simulateQ_dealtSide_treeUniv (aes := aes), StateT.run_map, simulateQ_map, StateT.run_map,
    support_map]
  -- The list stays a variable, so that no local has the type of a run over all bottom trees.
  have hmem : ∀ b, b ∈ List.finRange (2 ^ LAYER_HEIGHT) := List.mem_finRange
  generalize List.finRange (2 ^ LAYER_HEIGHT) = L at hmem ⊢
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨hdealer, hcorrupt, hbound, hin, -, hlog⟩ := treeAnswers_state aes D L p w y hy
  exact ⟨hdealer, hcorrupt, hbound, fun b => hin b (hmem b), hlog⟩

/-- An invariant of the state and the world of a `mapM` in a state monad over the stream world,
from one step for each element. -/
private theorem mapM_run_keep {α β σ : Type} (f : α → StateT σ (OracleComp (unifSpec + StreamWorld HashSpec C)) β)
    (I : σ → World HashSpec C → Prop)
    (hstep : ∀ a s w (z : (β × σ) × World HashSpec C), I s w →
      z ∈ support ((simulateQ worldImpl ((f a).run s)).run w) → I z.1.2 z.2) :
    ∀ (L : List α) (s : σ) (w : World HashSpec C) (z : (List β × σ) × World HashSpec C), I s w →
      z ∈ support ((simulateQ worldImpl ((L.mapM f).run s)).run w) → I z.1.2 z.2 := by
  intro L
  induction L with
  | nil =>
    intro s w z hI hz
    simp only [List.mapM_nil, StateT.run_pure, simulateQ_pure, support_pure,
      Set.mem_singleton_iff] at hz
    rw [hz]
    exact hI
  | cons a L ih =>
    intro s w z hI hz
    simp only [List.mapM_cons, StateT.run_bind, simulateQ_bind, mem_support_bind_iff,
      StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨y, hy, y', hy', rfl⟩ := hz
    exact ih y.1.2 y.2 y' (hstep a s w y hI hy) hy'

/-- Tree answers on a list of bottom trees preserve the settled trees in the operator state. -/
private theorem treeAnswers_settled (L : List (Fin (2 ^ LAYER_HEIGHT)))
    (p : Tsig.SignerState C × QueryLog (Tsig.OperatorSpec C)) (w : World HashSpec C)
    (settled : DealerTreesSettled (hiddenHash (romHash C aes) D).toHash p.1 w)
    (z : (List (Option (Tsig.BottomTree × Digest)) ×
      (Tsig.SignerState C × QueryLog (Tsig.OperatorSpec C))) × World HashSpec C)
    (hz : z ∈ support ((simulateQ worldImpl ((L.mapM fun b =>
      (StateT.mk fun p => (fun x => (x.1, (x.2, p.2 ++ [⟨Tsig.Request.tree b, x.1⟩]))) <$>
        Tsig.answer (hiddenHash (romHash C aes) D).toHash p.1 (.tree b) :
        StateT (Tsig.SignerState C × QueryLog (Tsig.OperatorSpec C))
          (OracleComp (unifSpec + StreamWorld HashSpec C)) (Option (Tsig.BottomTree × Digest)))).run
        p)).run w)) :
    DealerTreesSettled (hiddenHash (romHash C aes) D).toHash z.1.2.1 z.2 := by
  refine mapM_run_keep _ (fun s w => DealerTreesSettled (hiddenHash (romHash C aes) D).toHash s.1 w)
    ?_ L p w z settled hz
  intro a s w' y hI hy
  rw [StateT.run_mk, simulateQ_map, StateT.run_map, support_map] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  exact (answer_dealerTreesSettled aes D s.1 (.tree a) w' x hx hI).2

include aes in
/-- Each bottom tree is in the cache with the settled value of `Tsig.bottomTree` in the output
world, when the cached trees at the start are settled. -/
private theorem dealtSide_treeUniv_settled (top : GenTree)
    (p : Tsig.SignerState C × QueryLog (Tsig.OperatorSpec C)) (w : World HashSpec C)
    (settled : DealerTreesSettled (hiddenHash (romHash C aes) D).toHash p.1 w) :
    support ((simulateQ worldImpl ((simulateQ (dealtSide D top) (treeUniv (C := C))).run p)).run w) ⊆
      {z | ∀ b, ∃ tree, z.1.2.1.trees b = some tree ∧
        Settled z.2 (Tsig.bottomTree (hiddenHash (romHash C aes) D).toHash p.1.dealer.publicParam
          p.1.dealer.seeds p.1.dealer.top b) tree} := by
  rw [simulateQ_dealtSide_treeUniv (aes := aes), StateT.run_map, simulateQ_map, StateT.run_map,
    support_map]
  -- The list stays a variable, so that no local has the type of a run over all bottom trees.
  have hmem : ∀ b, b ∈ List.finRange (2 ^ LAYER_HEIGHT) := List.mem_finRange
  generalize List.finRange (2 ^ LAYER_HEIGHT) = L at hmem ⊢
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨hdealer, -, -, hin, -, -⟩ := treeAnswers_state aes D L p w y hy
  have hsettled := treeAnswers_settled aes D L p w settled y hy
  intro b
  obtain ⟨tree, htree⟩ := Option.isSome_iff_exists.1 (hin b (hmem b))
  refine ⟨tree, htree, ?_⟩
  have h := hsettled b tree htree
  rwa [hdealer] at h

omit aes D in
/-- Corrupting the listed members of the coalition marks them corrupt and preserves all other
operator state. -/
private theorem corrupt_mapM_state {ι : Type} {hs : OracleSpec ι} (H : Tsig.Hash C (OracleComp (unifSpec + hs)))
    (D : Coalition C) :
    ∀ (l : List C.Party) (st : Tsig.SignerState C), st.corrupt ⊆ D.1 →
      ∀ z ∈ support (((l.mapM fun i => if i ∈ D.1 then
          Tsig.operatorOracle (Tsig.scheme C H) (.corrupt i) else
          (pure none : GameM hs C (Option (Tsig.Keys C)))).run st).run),
        z.1.2 = { st with corrupt := st.corrupt ∪ (l.filter (· ∈ D.1)).toFinset }
  | [], st, _, z, hz => by
    simp only [List.mapM_nil, StateT.run_pure, WriterT.run_pure', support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    simp
  | i :: l, st, hsub, z, hz => by
    rw [List.mapM_cons, StateT.run_bind, WriterT.run_bind'] at hz
    obtain ⟨p, hp, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
    have hpst : p.1.2 = { st with corrupt := if i ∈ D.1 then insert i st.corrupt else st.corrupt } := by
      by_cases hi : i ∈ D.1
      · have hcard : ¬ C.t - 1 < (insert i st.corrupt).card :=
          not_lt.2 ((Finset.card_le_card (Finset.insert_subset hi hsub)).trans D.2)
        simp only [hi, ↓reduceIte, Tsig.operatorOracle, Tsig.scheme, StateT.run, WriterT.run,
          StateT.mk, WriterT.mk, Tsig.answer, hcard, map_pure] at hp
        subst hp
        simp [hi]
      · simp only [hi, ↓reduceIte, StateT.run_pure, WriterT.run_pure', support_pure,
          Set.mem_singleton_iff] at hp
        subst hp
        simp [hi]
    have hsub' : p.1.2.corrupt ⊆ D.1 := by
      rw [hpst]
      dsimp only
      split_ifs with hi
      · exact Finset.insert_subset hi hsub
      · exact hsub
    simp only [support_map, Set.mem_image] at hz
    obtain ⟨q, hq, rfl⟩ := hz
    rw [StateT.run_bind, WriterT.run_bind'] at hq
    obtain ⟨r, hr, hq⟩ := (mem_support_bind_iff _ _ _).1 hq
    have hrst := corrupt_mapM_state H D l p.1.2 hsub' r hr
    simp only [StateT.run_pure, WriterT.run_pure', map_pure, support_pure,
      Set.mem_singleton_iff] at hq
    subst hq
    simp only [Prod.map, id] at hrst ⊢
    rw [hrst, hpst]
    by_cases hi : i ∈ D.1 <;> simp [hi, Finset.insert_union, Finset.union_insert]

omit aes D in
/-- Starting with no corruptions, corrupting the coalition changes only the corruption field
and sets it to the coalition. -/
theorem corruptCoalition_state {ι : Type} {hs : OracleSpec ι}
    (H : Tsig.Hash C (OracleComp (unifSpec + hs))) (D : Coalition C) (st : Tsig.SignerState C)
    (hst : st.corrupt = ∅) :
    ∀ z ∈ support (((corruptCoalition H D).run st).run), z.1.2 = { st with corrupt := D.1 } := by
  intro z hz
  unfold corruptCoalition at hz
  rw [StateT.run_bind, WriterT.run_bind'] at hz
  obtain ⟨p, hp, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
  have hpst := corrupt_mapM_state H D C.parties st (by rw [hst]; exact Finset.empty_subset _) p hp
  simp only [StateT.run_pure, WriterT.run_pure', map_pure, support_pure,
    Set.mem_singleton_iff] at hz
  subst hz
  have hfilter : (C.parties.filter (· ∈ D.1)).toFinset = D.1 := by
    ext i
    simp [Committee.parties]
  simp only [Prod.map, id]
  rw [hpst, hst, hfilter, Finset.empty_union]

include aes in
/-- If the initial cached trees are settled, the tree phase leaves each bottom tree settled in
the cache and appends only tree entries to the initial log. -/
theorem dealtSide_treeUniv_dealt (top : GenTree)
    (p : Tsig.SignerState C × QueryLog (Tsig.OperatorSpec C)) (w : World HashSpec C)
    (settled : DealerTreesSettled (hiddenHash (romHash C aes) D).toHash p.1 w) :
    support ((simulateQ worldImpl ((simulateQ (dealtSide D top) (treeUniv (C := C))).run p)).run w) ⊆
      {z | ∃ trees : Fin (2 ^ LAYER_HEIGHT) → Option Tsig.BottomTree,
        z.1.2.1 = { p.1 with trees := fun b => some (trees b) } ∧
        (∀ b, Settled z.2 (Tsig.bottomTree (hiddenHash (romHash C aes) D).toHash
          p.1.dealer.publicParam p.1.dealer.seeds p.1.dealer.top b) (trees b)) ∧
        ∃ entries, z.1.2.2 = p.2 ++ entries ∧ ∀ e ∈ entries, IsTreeEntry e = true} := by
  refine (Set.subset_inter (dealtSide_treeUniv_state aes D top p w)
    (dealtSide_treeUniv_settled aes D top p w settled)).trans ?_
  rintro ⟨⟨r, ⟨⟨dealer, corrupt, bound, cache⟩, log⟩⟩, w'⟩
    ⟨⟨hdealer, hcorrupt, hbound, -, hlog⟩, hset⟩
  choose trees htrees hsettled using hset
  refine ⟨trees, ?_, hsettled, hlog⟩
  simp only at hdealer hcorrupt hbound htrees ⊢
  rw [hdealer, hcorrupt, hbound, show cache = fun b => some (trees b) from funext htrees]

omit aes in
/-- The dealer state of the hybrid with the trees of the tree phase is the state after the
corruption of the coalition with these trees, and the log of the dealer side gives the log
of the forger. -/
theorem dealtSideOf_dealerStart (param : PublicParam) (seeds : C.Term → Seed) (pairs : C.Pair → Seed)
    (top : GenTree) (trees : Fin (2 ^ LAYER_HEIGHT) → Option Tsig.BottomTree)
    (prefixL prefixR : QueryLog (Tsig.OperatorSpec C)) :
    dealtSideOf (fun b => some (trees b)) prefixL prefixR
        (dealerStateOf (keysDealerState D param seeds pairs top) SignState.init, prefixL) =
      ({ { dealerStartState param seeds pairs top.toTop with corrupt := D.1 } with
          trees := fun b => some (trees b) }, prefixR) := by
  simp [dealtSideOf, dealerStateOf, keysDealerState, dealerStartState, SignState.init]

omit aes D in
/-- Tree entries after a log release no operator. -/
theorem signersAt_append_trees (log entries : QueryLog (Tsig.OperatorSpec C))
    (trees : ∀ e ∈ entries, IsTreeEntry e = true) (leafIndex : LeafIndex) (message : Message) :
    Tsig.signersAt (log ++ entries) leafIndex message = Tsig.signersAt log leafIndex message := by
  have none : entries.filter (fun e => !IsTreeEntry e) = [] :=
    List.filter_eq_nil_iff.2 fun e he => by simp [trees e he]
  rw [← signersAt_filter_not_tree leafIndex message (log ++ entries), List.filter_append, none,
    List.append_nil, signersAt_filter_not_tree]

omit aes D in
/-- When each settled answer of `impl` is the answer `answers`, a settled value of `simulateQ
impl oa` is the run of `oa` on `answers`. -/
private theorem settled_simulateQ_eq {κ α : Type} {spec : OracleSpec κ}
    (impl : QueryImpl spec (OracleComp (unifSpec + StreamWorld HashSpec C)))
    (answers : QueryImpl spec Id) (w : World HashSpec C)
    (hanswers : ∀ q v, Settled w (impl q) v → answers q = v) (oa : OracleComp spec α) (a : α)
    (h : Settled w (simulateQ impl oa) a) : a = (simulateQ answers oa).run := by
  induction oa using OracleComp.inductionOn generalizing a with
  | pure b =>
    rw [simulateQ_pure] at h
    exact Settled.unique h (Settled.of_pure _ _)
  | query_bind q k ih =>
    rw [simulateQ_query_bind] at h
    obtain ⟨v, hv, hk⟩ := Settled.bind_inv h
    rw [ih v a hk, simulateQ_query_bind, ← hanswers q v hv]
    rfl

omit aes D in
/-- The top tree of `KeyGen` commutes with a map of monads. -/
private theorem map_topTree {m n : Type → Type} [Monad m] [Monad n] {F : ∀ {α}, m α → n α}
    (hF : Cslib.IsMonadHom m n F) (hash : Tsig.Hash C m) (publicParam : PublicParam)
    (seeds : C.Term → Seed) :
    F (Tsig.topTree hash publicParam seeds) = Tsig.topTree (mapHash F hash) publicParam seeds := by
  simp only [Tsig.topTree, Tsig.chainEnds, chainStarts, Xmss.chain, chainStep, hF.map_bind,
    hF.map_pure, map_ofFnInOrder hF, map_wotsChain hF, map_th hF, map_thresholdPrf hF,
    map_treeRoot hF]
  rfl

omit aes D in
/-- A settled top tree of `KeyGen` and a settled top tree of the dealer in one world give the
same chain ends and root. -/
private theorem topTree_settled_eq (H : Tsig.Hash C (OracleComp (unifSpec + StreamWorld HashSpec C)))
    (publicParam : PublicParam) (seeds : C.Term → Seed) (w : World HashSpec C) (t : Tsig.TopTree)
    (g : GenTree) (ht : Settled w (Tsig.topTree H publicParam seeds) t)
    (hg : Settled w (dealerTree H publicParam seeds .top) g) : g.toTop = t := by
  let answers : QueryImpl hashQuerySpec Id := fun q => match q with
    | .lanes x => settledValue w (H.lanes x) (default : Lanes4)
    | .prf seed x => settledValue w (H.prf seed x) (⟨0, 0⟩ : Digest)
  have hanswers : ∀ q v, Settled w (hashQueryImpl H q) v → answers q = v := by
    intro q v hv
    cases q with
    | lanes x => exact settledValue_eq _ hv
    | prf seed x => exact settledValue_eq _ hv
  have free : mapHash (fun {_} oa => simulateQ (hashQueryImpl H) oa) freeHash =
      (⟨H.lanes, H.prf, fun _ _ _ _ => pure ⟨0, 0⟩⟩ :
        Tsig.Hash C (OracleComp (unifSpec + StreamWorld HashSpec C))) := by
    simp only [mapHash, freeHash, simulateQ_pure]
    congr 1
    · funext x
      exact simulateQ_spec_query _ _
    · funext seed x
      exact simulateQ_spec_query _ _
  have htop : t = (simulateQ answers (Tsig.topTree freeHash publicParam seeds)).run := by
    refine settled_simulateQ_eq (hashQueryImpl H) answers w hanswers _ t ?_
    rw [map_topTree (simulateQ_isMonadHom (hashQueryImpl H)), free]
    exact ht
  have hdealer : g = (simulateQ answers (dealerTree freeHash publicParam seeds .top)).run := by
    refine settled_simulateQ_eq (hashQueryImpl H) answers w hanswers _ g ?_
    rw [map_dealerTree (simulateQ_isMonadHom (hashQueryImpl H)), free]
    exact hg
  rw [htop, hdealer, map_topTree (simulateQ_isMonadHom answers),
    map_dealerTree (simulateQ_isMonadHom answers)]
  exact topTreeAgrees _ _ _

/-- The top tree of `KeyGen` on the hidden hash of the dealer is the lift of the top tree on the
hash of the signing. -/
theorem topTree_hiddenHash (publicParam : PublicParam) (seeds : C.Term → Seed) :
    Tsig.topTree (hiddenHash (romHash C aes) D).toHash publicParam seeds =
      liftStreams (C := C) (Tsig.topTree (Tsig.romHash C) publicParam seeds) :=
  (map_topTree liftStreams_isMonadHom (Tsig.romHash C) publicParam seeds).symm

/-- After both top-tree computations under the hidden hash, every output of the dealer gives
the same top tree as `KeyGen`. -/
private theorem topTree_dealerTree_agree (publicParam : PublicParam) (seeds : C.Term → Seed)
    (w : World HashSpec C) :
    support ((simulateQ worldImpl
      (Tsig.topTree (hiddenHash (romHash C aes) D).toHash publicParam seeds >>= fun t =>
        dealerTree (hiddenHash (romHash C aes) D).toHash publicParam seeds .top >>= fun g =>
          pure (t, g))).run w) ⊆ {z | z.1.2.toTop = z.1.1} := by
  intro z hz
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨y, hy, hz⟩ := hz
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨x, hx, hz⟩ := hz
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  have hl : ∀ x, AllQueriesSatisfy ((hiddenHash (romHash C aes) D).toHash.lanes x)
      (IsNoCoin HashSpec C) := fun x => noCoin_liftStreams ((romHash_hashOnly aes).1 x)
  have ht : Settled y.2 (Tsig.topTree (hiddenHash (romHash C aes) D).toHash publicParam seeds) y.1 :=
    replays_of_noCoin (topTree_allQueries_byte24 _ (fun x _ => hl x) (noCoin_prf aes D)
      publicParam seeds) w y hy
  have hg := dealerTree_settled_of_run aes D publicParam seeds .top y.2 x hx
  exact topTree_settled_eq _ publicParam seeds x.2 y.1 x.1 (ht.mono (run_support_le _ _ _ hx)) hg

/-- The lift of the corruption of the coalition on the hash of the signing is the corruption on
the hidden hash of the dealer. -/
theorem liftStreams_corruptCoalition (st : Tsig.SignerState C) :
    liftStreams (C := C) (((corruptCoalition (Tsig.romHash C) D).run st).run) =
      ((corruptCoalition (hiddenHash (romHash C aes) D).toHash D).run st).run := by
  unfold Dkg.liftStreams
  rw [← run_gameHom, corruptCoalition_map]
  -- A corruption reads no hash, so the two hashes give one corruption.
  unfold corruptCoalition Tsig.operatorOracle Tsig.scheme
  rfl

omit aes D in
/-- The lift of a computation of coins is the computation of coins in the stream world. -/
theorem liftStreams_liftComp {β : Type} (x : ProbComp β) :
    liftStreams (C := C) (liftComp x (unifSpec + HashSpec)) =
      liftComp x (unifSpec + StreamWorld HashSpec C) := by
  induction x using OracleComp.inductionOn with
  | pure b => simp [Dkg.liftStreams]
  | query_bind t k ih =>
    unfold Dkg.liftStreams at ih ⊢
    rw [liftComp_bind, liftComp_bind, simulateQ_bind]
    congr 1
    funext u
    exact ih u

/-- On the hidden hash, a computation after the two top trees has the law of the computation
after the tree of the dealer alone, with its top part in the place of the top tree of
`KeyGen`. -/
theorem prEvent_topTree_dealerTree {γ : Type} (publicParam : PublicParam) (seeds : C.Term → Seed)
    (k : Tsig.TopTree → GenTree → OracleComp (unifSpec + StreamWorld HashSpec C) γ)
    (w : World HashSpec C) (q : γ → Prop) :
    Pr{let z ← law (Tsig.topTree (hiddenHash (romHash C aes) D).toHash publicParam seeds >>= fun t =>
        dealerTree (hiddenHash (romHash C aes) D).toHash publicParam seeds .top >>= fun g =>
          k t g) w}[q z] =
      Pr{let z ← law (dealerTree (hiddenHash (romHash C aes) D).toHash publicParam seeds .top >>=
        fun g => k g.toTop g) w}[q z] := by
  set H := (hiddenHash (romHash C aes) D).toHash
  have split : (Tsig.topTree H publicParam seeds >>= fun t =>
      dealerTree H publicParam seeds .top >>= fun g => k t g) =
      (Tsig.topTree H publicParam seeds >>= fun t =>
        dealerTree H publicParam seeds .top >>= fun g => pure (t, g)) >>= fun x => k x.1 x.2 := by
    simp only [bind_assoc, pure_bind]
  have drop : (Tsig.topTree H publicParam seeds >>= fun _ =>
      dealerTree H publicParam seeds .top >>= fun g => k g.toTop g) =
      (Tsig.topTree H publicParam seeds >>= fun t =>
        dealerTree H publicParam seeds .top >>= fun g => pure (t, g)) >>= fun x =>
          k x.2.toTop x.2 := by
    simp only [bind_assoc, pure_bind]
  rw [split, prEvent_law_bind_congr_support _ _ (fun x => k x.2.toTop x.2) w q fun x hx => by
    rw [(topTree_dealerTree_agree aes D publicParam seeds w hx : x.1.2.toTop = x.1.1)],
    ← drop, prEvent_law_drop_all]

end Test

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing
