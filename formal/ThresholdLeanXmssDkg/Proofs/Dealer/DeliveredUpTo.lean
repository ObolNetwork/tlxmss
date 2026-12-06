module

public import ThresholdLeanXmssDkg.Proofs.Dealer.DeliveredForgeryTest

/-!
# Comparing the dealer and forger after tree requests

From a settled tree phase without a failed bottom tree, the dealer's main program and test
accept at most as often as the forger and its check.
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

/-- A `mapM` in a state monad over the stream world reads only settled values, when each step
reads only settled values from each state with the invariant `I`. -/
private theorem mapM_run_settled {α β σ : Type}
    (f : α → StateT σ (OracleComp (unifSpec + StreamWorld HashSpec C)) β) (v : α → β)
    (I : σ → Prop) (w : World HashSpec C)
    (hstep : ∀ a s, I s → ∃ s', I s' ∧ Settled w ((f a).run s) (v a, s')) :
    ∀ (L : List α) (s : σ), I s → ∃ s', I s' ∧ Settled w ((L.mapM f).run s) (L.map v, s') := by
  intro L
  induction L with
  | nil =>
    intro s hs
    exact ⟨s, hs, by simpa using Settled.of_pure w (([] : List β), s)⟩
  | cons a L ih =>
    intro s hs
    obtain ⟨s1, hs1, h1⟩ := hstep a s hs
    obtain ⟨s2, hs2, h2⟩ := ih s1 hs1
    refine ⟨s2, hs2, ?_⟩
    rw [List.mapM_cons, StateT.run_bind, List.map_cons]
    refine h1.bind ?_
    rw [StateT.run_bind]
    refine h2.bind ?_
    simpa using Settled.of_pure w ((v a :: L.map v), s2)

/-- A tree answer of the operators reads only settled values, when the bottom tree and its opened
randomizer are settled and the cache holds nothing else for that tree. -/
private theorem answer_tree_settled (H : Tsig.Hash C (OracleComp (unifSpec + StreamWorld HashSpec C)))
    (st : Tsig.SignerState C) (b : Fin (2 ^ LAYER_HEIGHT)) (w : World HashSpec C)
    (tree : Option Tsig.BottomTree) (opened : Digest)
    (hcache : st.trees b = none ∨ st.trees b = some tree)
    (built : Settled w (Tsig.bottomTree H st.dealer.publicParam st.dealer.seeds st.dealer.top b)
      tree)
    (hopened : Settled w (Tsig.F H st.dealer.seeds (.randomizer .top (UInt32.ofNat b.val)))
      opened) :
    Settled w (Tsig.answer H st (.tree b))
      (tree.map (·, opened), { st with trees := Function.update st.trees b (some tree) }) := by
  have once : Settled w (Tsig.bottomOnce H st b)
      (tree, { st with trees := Function.update st.trees b (some tree) }) := by
    unfold Tsig.bottomOnce
    rcases hcache with h | h
    · simp only [h]
      exact built.bind (Settled.of_pure _ _)
    · have e : Function.update st.trees b (some tree) = st.trees := by
        rw [← h]
        exact Function.update_eq_self b st.trees
      simp only [h, e]
      exact Settled.of_pure _ _
  simp only [Tsig.answer]
  refine once.bind ?_
  cases tree with
  | none => exact Settled.of_pure _ _
  | some t => exact hopened.bind (Settled.of_pure _ _)

/-- A settled bottom tree of `KeyGen` has the chains, the commitments and the root of the settled
tree of the dealer. -/
private theorem bottomTree_settled_dealerTree
    (H : Tsig.Hash C (OracleComp (unifSpec + StreamWorld HashSpec C))) (publicParam : PublicParam)
    (seeds : C.Term → Seed) (top : Tsig.TopTree) (b : Fin (2 ^ LAYER_HEIGHT))
    (w : World HashSpec C) (t : Tsig.BottomTree) (gen : GenTree)
    (ht : Settled w (Tsig.bottomTree H publicParam seeds top b) (some t))
    (hg : Settled w (dealerTree H publicParam seeds (.bottom b)) gen) :
    (⟨t.cpk, t.commitments, t.root⟩ : GenTree) = gen := by
  rw [bottomTree_eq_bind_dealerTree] at ht
  obtain ⟨gen', hgen', hafter⟩ := ht.bind_inv
  obtain rfl := Settled.unique hgen' hg
  unfold bottomTreeAfter at hafter
  obtain ⟨signed, -, hafter⟩ := hafter.bind_inv
  rcases signed with _ | ⟨randomizer, chainValues⟩
  · exact absurd (Settled.unique hafter (Settled.of_pure _ _)) (by simp)
  · obtain ⟨path, -, hafter⟩ := hafter.bind_inv
    obtain ⟨topRoot, -, hafter⟩ := hafter.bind_inv
    split_ifs at hafter
    · exact absurd (Settled.unique hafter (Settled.of_pure _ _)) (by simp)
    · obtain rfl := Option.some.inj (Settled.unique hafter (Settled.of_pure _ _))
      rfl

/-- A settled bottom tree of `KeyGen` settles the bottom tree of the dealer. -/
private theorem dealerTree_settled_of_bottomTree
    (H : Tsig.Hash C (OracleComp (unifSpec + StreamWorld HashSpec C))) (publicParam : PublicParam)
    (seeds : C.Term → Seed) (top : Tsig.TopTree) (b : Fin (2 ^ LAYER_HEIGHT))
    (w : World HashSpec C) (t : Option Tsig.BottomTree)
    (ht : Settled w (Tsig.bottomTree H publicParam seeds top b) t) :
    ∃ gen, Settled w (dealerTree H publicParam seeds (.bottom b)) gen := by
  rw [bottomTree_eq_bind_dealerTree] at ht
  obtain ⟨gen, hgen, -⟩ := ht.bind_inv
  exact ⟨gen, hgen⟩

section UpTo

variable (aes : Aes) (D : Coalition C) [Field E] [Algebra Bit E] (K : Constants C E)
  (circuits : RowCircuits) (settings : Settings) (ceremonies : ℕ)

/-- **The tree phase of the forger reads only settled values** when each bottom tree and each
opened randomizer of the dealer is settled and the cache holds only these trees. -/
theorem dealtSide_treeUniv_run_settled (top : GenTree)
    (p : Tsig.SignerState C × QueryLog (Tsig.OperatorSpec C)) (w : World HashSpec C)
    (trees : Fin (2 ^ LAYER_HEIGHT) → Option Tsig.BottomTree)
    (opened : Fin (2 ^ LAYER_HEIGHT) → Digest)
    (hcache : ∀ b, p.1.trees b = none ∨ p.1.trees b = some (trees b))
    (built : ∀ b, Settled w (Tsig.bottomTree (hiddenHash (romHash C aes) D).toHash
      p.1.dealer.publicParam p.1.dealer.seeds p.1.dealer.top b) (trees b))
    (hopened : ∀ b, Settled w (Tsig.F (hiddenHash (romHash C aes) D).toHash p.1.dealer.seeds
      (.randomizer .top (UInt32.ofNat b.val))) (opened b)) :
    ∃ s', Settled w ((simulateQ (dealtSide D top) (treeUniv (C := C))).run p)
      (fun b => (trees b).map (·, opened b), s') := by
  have hstep : ∀ (b : Fin (2 ^ LAYER_HEIGHT)) (s : Tsig.SignerState C × QueryLog (Tsig.OperatorSpec C)),
      (s.1.dealer = p.1.dealer ∧ ∀ b, s.1.trees b = none ∨ s.1.trees b = some (trees b)) →
      ∃ s', (s'.1.dealer = p.1.dealer ∧ ∀ b, s'.1.trees b = none ∨ s'.1.trees b = some (trees b)) ∧
        Settled w ((StateT.mk fun p => (fun x => (x.1, (x.2, p.2 ++ [⟨Tsig.Request.tree b, x.1⟩]))) <$>
          Tsig.answer (hiddenHash (romHash C aes) D).toHash p.1 (.tree b) :
          StateT (Tsig.SignerState C × QueryLog (Tsig.OperatorSpec C))
            (OracleComp (unifSpec + StreamWorld HashSpec C)) (Option (Tsig.BottomTree × Digest))).run s)
          ((trees b).map (·, opened b), s') := by
    rintro b s ⟨hdealer, hs⟩
    refine ⟨({ s.1 with trees := Function.update s.1.trees b (some (trees b)) },
      s.2 ++ [⟨.tree b, (trees b).map (·, opened b)⟩]), ⟨hdealer, fun b' => ?_⟩, ?_⟩
    · by_cases hb : b' = b
      · subst hb
        right
        simp
      · simp only [Function.update_of_ne hb]
        exact hs b'
    · rw [StateT.run_mk]
      have step := answer_tree_settled (hiddenHash (romHash C aes) D).toHash s.1 b w (trees b)
        (opened b) (hs b) (by rw [hdealer]; exact built b) (by rw [hdealer]; exact hopened b)
      exact step.map' _
  rw [simulateQ_dealtSide_treeUniv (aes := aes), StateT.run_map]
  obtain ⟨s', -, h⟩ := mapM_run_settled _ (fun b => (trees b).map (·, opened b))
    (fun s : Tsig.SignerState C × QueryLog (Tsig.OperatorSpec C) =>
      s.1.dealer = p.1.dealer ∧ ∀ b, s.1.trees b = none ∨ s.1.trees b = some (trees b)) w hstep
    (List.finRange (2 ^ LAYER_HEIGHT)) p ⟨rfl, hcache⟩
  refine ⟨s', ?_⟩
  have e : ∀ b : Fin (2 ^ LAYER_HEIGHT),
      ((List.finRange (2 ^ LAYER_HEIGHT)).map fun b => (trees b).map (·, opened b)).getD b.val
        none = (trees b).map (·, opened b) := fun b => by simp
  have hm := h.map' (fun x => (fun b : Fin (2 ^ LAYER_HEIGHT) => x.1.getD b.val none, x.2))
  simpa only [e] using hm

/-- After a settled tree phase, the operator state holds a settled cache entry for each bottom
tree, and only tree entries follow the initial log. -/
private theorem dealtSide_treeUniv_settled_dealt (top : GenTree)
    (p : Tsig.SignerState C × QueryLog (Tsig.OperatorSpec C)) (w : World HashSpec C)
    (settled : DealerTreesSettled (hiddenHash (romHash C aes) D).toHash p.1 w)
    (res : Fin (2 ^ LAYER_HEIGHT) → Option (Tsig.BottomTree × Digest))
    (s' : Tsig.SignerState C × QueryLog (Tsig.OperatorSpec C))
    (h : Settled w ((simulateQ (dealtSide D top) (treeUniv (C := C))).run p) (res, s')) :
    ∃ trees : Fin (2 ^ LAYER_HEIGHT) → Option Tsig.BottomTree,
      s'.1 = { p.1 with trees := fun b => some (trees b) } ∧
      (∀ b, Settled w (Tsig.bottomTree (hiddenHash (romHash C aes) D).toHash
        p.1.dealer.publicParam p.1.dealer.seeds p.1.dealer.top b) (trees b)) ∧
      ∃ entries, s'.2 = p.2 ++ entries ∧ ∀ e ∈ entries, IsTreeEntry e = true := by
  have sub := dealtSide_treeUniv_dealt aes D top p w settled
  unfold Settled at h
  rw [h, support_pure, Set.singleton_subset_iff] at sub
  exact sub

/-- A bottom tree of `KeyGen` on the hidden hash of the dealer is the lift of the bottom tree on the
hash of the signing. -/
theorem bottomTree_hiddenHash (publicParam : PublicParam) (seeds : C.Term → Seed)
    (top : Tsig.TopTree) (b : Fin (2 ^ LAYER_HEIGHT)) :
    Tsig.bottomTree (hiddenHash (romHash C aes) D).toHash publicParam seeds top b =
      liftStreams (C := C) (Tsig.bottomTree (Tsig.romHash C) publicParam seeds top b) :=
  (ThresholdLeanXmss.Reduction.MapMonad.bottomTree_map_monad
    (fun {β} (x : OracleComp (unifSpec + HashSpec) β) => Dkg.liftStreams (C := C) x)
    (fun b => by simp [Dkg.liftStreams]) (fun x f => by simp [Dkg.liftStreams]) _ publicParam seeds
    top b).symm

/-- **The main and the test of the dealer against the tree phase, the main and the check of the
forger** after the corruption, in a world where the top tree, each bottom tree and each opened
randomizer of the dealer are settled and no bottom tree fails. -/
theorem dealerMain_le_treePhase (A : DkgForger HashSpec C E) (state : A.net.State)
    (keys : C.Party → Option (Tsig.Keys C)) (start : HybridStarts D (state, keys, true))
    (shaped : KeysShaped D keys) (fresh : C.Term → Seed) (pairs : C.Pair → Seed) (top : GenTree)
    (corrupt : ((C.Party → Option (Tsig.Keys C)) × Tsig.SignerState C) ×
      QueryLog (Tsig.OperatorSpec C))
    (hcorrupt : corrupt.1.2 = { dealerStartState (gameParam D keys) (dealtSeeds D keys fresh)
      (dealtPairs D keys pairs) top.toTop with corrupt := D.1 })
    (w : World HashSpec C)
    (settledTop : Settled w (dealerTree (hiddenHash (romHash C aes) D).toHash (gameParam D keys)
      (dealtSeeds D keys fresh) .top) top)
    (trees : Fin (2 ^ LAYER_HEIGHT) → Option Tsig.BottomTree)
    (opened : Fin (2 ^ LAYER_HEIGHT) → Digest)
    (built : ∀ b, Settled w (Tsig.bottomTree (hiddenHash (romHash C aes) D).toHash
      (gameParam D keys) (dealtSeeds D keys fresh) top.toTop b) (trees b))
    (hopened : ∀ b, Settled w (Tsig.F (hiddenHash (romHash C aes) D).toHash
      (dealtSeeds D keys fresh) (.randomizer .top (UInt32.ofNat b.val))) (opened b))
    (present : ∀ b, (trees b).isSome) :
    Pr{let b ← law ((simulateQ (dealerMainImpl aes D K circuits settings ceremonies A top
          (dealerStateOf (keysDealerState D (gameParam D keys) (dealtSeeds D keys fresh)
            (dealtPairs D keys pairs) top) SignState.init, corrupt.2)
          (gameSeeds D (committed true fun i => (keys i).map (ThresholdLeanXmss.Mpc.hiddenKeys D fresh pairs i)))
          (gameSeeds D (committed true keys)) (committed true keys)) A.main).run
          ⟨state, ⟨committed true fun i => (keys i).map (ThresholdLeanXmss.Mpc.hiddenKeys D fresh pairs i), []⟩,
            seedsDiffer D (fun i => (keys i).map (ThresholdLeanXmss.Mpc.hiddenKeys D fresh pairs i)) ||
              split D (committed true fun i => (keys i).map (ThresholdLeanXmss.Mpc.hiddenKeys D fresh pairs i)),
            (dealerStateOf (keysDealerState D (gameParam D keys) (dealtSeeds D keys fresh)
              (dealtPairs D keys pairs) top) SignState.init, corrupt.2)⟩ >>= fun x =>
          match heldTree D x.2.held.public .top with
          | some _ => dealerTest aes D top x.2.aux.1 x.2.aux.2 x.1
          | none => pure false) w}[b = true] ≤
      Pr{let b ← law ((simulateQ (dealtSide D top) (treeUniv (C := C))).run
          (corrupt.1.2, corrupt.2) >>= fun phase =>
        (simulateQ (flatForgerImpl aes D K circuits settings ceremonies top
          ⟨corrupt.1.1, phase.1, top, fun _ => ⟨0, 0⟩⟩ (gameSeeds D (committed true keys))
          (committed true keys) A) A.main).run (ceremonySeedState D state keys true (), phase.2) >>=
            fun y => Tsig.checkForgery (Tsig.scheme C (hiddenHash (romHash C aes) D).toHash)
              ⟨⟨top.toTop.root, gameParam D keys⟩, top.toTop⟩
              (dealerStartState (gameParam D keys) (dealtSeeds D keys fresh)
                (dealtPairs D keys pairs) top.toTop)
              (y.1, y.2.2.2)) w}[b = true] := by
  have hcommitted : ∀ {α : Type} (f : C.Party → Option α), committed true f = f :=
    fun f => funext fun _ => ite_eq_left_iff.2 (fun h => absurd rfl h)
  have hdealer : corrupt.1.2.dealer = ⟨gameParam D keys, dealtSeeds D keys fresh,
      dealtPairs D keys pairs, top.toTop⟩ := by
    rw [hcorrupt]
    rfl
  obtain ⟨s', hs'⟩ := dealtSide_treeUniv_run_settled aes D top (corrupt.1.2, corrupt.2) w trees
    opened (fun b => Or.inl (by rw [hcorrupt]; rfl))
    (fun b => by
      show Settled w (Tsig.bottomTree _ corrupt.1.2.dealer.publicParam corrupt.1.2.dealer.seeds
        corrupt.1.2.dealer.top b) (trees b)
      rw [hdealer]
      exact built b)
    (fun b => by
      show Settled w (Tsig.F _ corrupt.1.2.dealer.seeds _) (opened b)
      rw [hdealer]
      exact hopened b)
  have settled0 : DealerTreesSettled (hiddenHash (romHash C aes) D).toHash corrupt.1.2 w := by
    intro b tree h
    rw [hcorrupt] at h
    exact absurd h (by simp [dealerStartState])
  obtain ⟨trees', hs'1, hs'trees, entries, hs'2, hentries⟩ :=
    dealtSide_treeUniv_settled_dealt aes D top (corrupt.1.2, corrupt.2) w settled0 _ s' hs'
  have htrees : trees' = trees := funext fun b => by
    have h := hs'trees b
    simp only [hdealer] at h
    exact Settled.unique h (built b)
  subst htrees
  have dk := dealerKeys_dealt start.2.1 shaped start.present fresh pairs top
  have hdealtSeeds : gameSeeds D (committed true fun i => (keys i).map (ThresholdLeanXmss.Mpc.hiddenKeys D fresh pairs i)) =
      dealtSeeds D keys fresh := by
    rw [hcommitted]
    exact dk.seeds
  have hdealtParam : gameParam D (committed true fun i => (keys i).map (ThresholdLeanXmss.Mpc.hiddenKeys D fresh pairs i)) =
      gameParam D keys := by
    rw [hcommitted]
    exact dk.gameParam
  have hkeysParam : gameParam D (committed true keys) = gameParam D keys := by
    rw [hcommitted]
  let reference : Tree → GenTree := fun tree => match tree with
    | .top => top
    | .bottom b => settledValue w (dealerTree (hiddenHash (romHash C aes) D).toHash (gameParam D keys)
        (dealtSeeds D keys fresh) (.bottom b)) top
  have settledRef : ∀ tree, Settled w (dealerTree (hiddenHash (romHash C aes) D).toHash
      (gameParam D keys) (dealtSeeds D keys fresh) tree) (reference tree) := by
    intro tree
    cases tree with
    | top => exact settledTop
    | bottom b =>
      obtain ⟨gen, hgen⟩ := dealerTree_settled_of_bottomTree _ _ _ _ b w _ (built b)
      show Settled w _ (settledValue w _ top)
      rw [settledValue_eq top hgen]
      exact hgen
  have hdata : ∀ tree, (⟨corrupt.1.1, fun b => (trees' b).map (·, opened b), top,
      fun _ => ⟨0, 0⟩⟩ : Dealt C).tree tree = some (reference tree) := by
    intro tree
    cases tree with
    | top => rfl
    | bottom b =>
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 (present b)
      obtain ⟨gen, hgen⟩ := dealerTree_settled_of_bottomTree _ _ _ _ b w _ (built b)
      show ((trees' b).map (·, opened b)).map _ = some (settledValue w _ top)
      rw [ht, settledValue_eq top hgen]
      have e := bottomTree_settled_dealerTree _ _ _ _ b w t gen (ht ▸ built b) hgen
      simp only [Option.map_some, e]
  have hflat : flatStateOf (committed true keys)
      (dealtSideOf (fun b => some (trees' b)) corrupt.2 (corrupt.2 ++ entries))
      (⟨state, ⟨committed true fun i => (keys i).map (ThresholdLeanXmss.Mpc.hiddenKeys D fresh pairs i), []⟩,
        seedsDiffer D (fun i => (keys i).map (ThresholdLeanXmss.Mpc.hiddenKeys D fresh pairs i)) ||
          split D (committed true fun i => (keys i).map (ThresholdLeanXmss.Mpc.hiddenKeys D fresh pairs i)),
        (dealerStateOf (keysDealerState D (gameParam D keys) (dealtSeeds D keys fresh)
          (dealtPairs D keys pairs) top) SignState.init, corrupt.2)⟩ :
        CeremonyState C A.net.State (DealerSide C)) =
      (ceremonySeedState D state keys true (), s') := by
    refine Prod.ext (forgerStateOf_dealerStart D state keys true fresh pairs _ start) ?_
    show dealtSideOf (fun b => some (trees' b)) corrupt.2 (corrupt.2 ++ entries)
      (dealerStateOf (keysDealerState D (gameParam D keys) (dealtSeeds D keys fresh)
        (dealtPairs D keys pairs) top) SignState.init, corrupt.2) = s'
    rw [dealtSideOf_dealerStart, show s' = (s'.1, s'.2) from rfl, hs'1, hs'2, hcorrupt]
  have hrun : (simulateQ worldImpl ((simulateQ (dealtSide D top) (treeUniv (C := C))).run
      (corrupt.1.2, corrupt.2))).run w = pure ((fun b => (trees' b).map (·, opened b), s'), w) := hs'
  rw [law_bind' ((simulateQ (dealtSide D top) (treeUniv (C := C))).run (corrupt.1.2, corrupt.2)),
    hrun, pure_bind]
  let dealtKeys : C.Party → Option (Tsig.Keys C) := fun i => (keys i).map (ThresholdLeanXmss.Mpc.hiddenKeys D fresh pairs i)
  let stD := keysDealerState D (gameParam D keys) (dealtSeeds D keys fresh) (dealtPairs D keys pairs) top
  let s0 : CeremonyState C A.net.State (DealerSide C) :=
    ⟨state, ⟨committed true dealtKeys, []⟩, seedsDiffer D dealtKeys || split D (committed true dealtKeys),
      (dealerStateOf stD SignState.init, corrupt.2)⟩
  have agrees : DealtSideAgrees aes D (committed true keys) trees' opened corrupt.2 s0 w :=
    ⟨forgerStateOf_public _ _ (committed_hiddenKeys_publicParam D fresh pairs keys true) s0 rfl,
      le_rfl, fun _ => Or.inl rfl, built, hopened⟩
  have good : DealtGood aes D (committed true keys) (committed true dealtKeys)
      (gameSeeds D (committed true dealtKeys)) trees' opened corrupt.2 reference s0 w := by
    refine ⟨rfl, agrees, ?_, ?_⟩
    · rw [hkeysParam, hdealtSeeds]
      exact settledRef
    · rw [hdealtParam, hdealtSeeds]
      exact settledRef
  have hlog : DealtLog stD.dealer corrupt.2 s0 := ⟨rfl, List.prefix_refl _⟩
  have key := dealerMain_test_le_flat aes D K circuits settings ceremonies A top
    (dealerStateOf stD SignState.init, corrupt.2) (gameSeeds D (committed true dealtKeys))
    (gameSeeds D (committed true keys)) (committed true keys) (committed true dealtKeys)
    ⟨corrupt.1.1, fun b => (trees' b).map (·, opened b), top, fun _ => ⟨0, 0⟩⟩ trees' opened
    corrupt.2 (corrupt.2 ++ entries) reference stD.dealer hdata
    (committed_hiddenKeys_publicParam D fresh pairs keys true) (fun _ => rfl)
    ⟨⟨top.toTop.root, gameParam D keys⟩, top.toTop⟩
    (dealerStartState (gameParam D keys) (dealtSeeds D keys fresh) (dealtPairs D keys pairs)
      top.toTop) rfl rfl
    (fun leafIndex message => signersAt_append_trees corrupt.2 entries hentries leafIndex message)
    A.main s0 w good hlog
  rw [hflat] at key
  exact key

end UpTo

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing
