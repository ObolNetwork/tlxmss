module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Matching.Run

/-!
# Uncharged calls in top signing sessions

Honest tree generation, search and signing preserve the query bound on the merged keys when
their target and search make no charged calls.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} {D : Coalition C} {u : {n : KeyName C // Hidden D n} → Seed} {w : SeedPriv C}

private theorem namedOver_chainRowAt (hn : C.n ≤ 32) {seeds : C.Term → Seed} (hseeds : SeedsPlaced D u w seeds)
    (publicParam : PublicParam) (layer : Layer) (e : UInt32) (i : Fin V) :
    IsQueryBoundP (chainRowAt (namedOver D u) publicParam seeds layer e i) (ChargedOver D w) 0 := by
  unfold chainRowAt
  refine isQueryBoundP_bind_zero _ _ (namedOver_F hn hseeds _) fun _ =>
    isQueryBoundP_bind_zero _ _ (namedOver_F hn hseeds _) fun _ =>
    isQueryBoundP_bind_zero _ _ (namedOver_F hn hseeds _) fun _ =>
    isQueryBoundP_bind_zero _ _ ?_ fun _ => isQueryBoundP_bind_zero _ _ ?_ fun _ =>
    isQueryBoundP_bind_zero _ _ ?_ fun _ => isQueryBoundP_pure _ _ _ <;>
  exact namedOver_th _ _ _

/-- The tree of the dealer by hidden name on placed seeds makes no charged call. -/
private theorem namedOver_dealerTree (hn : C.n ≤ 32) {seeds : C.Term → Seed} (hseeds : SeedsPlaced D u w seeds)
    (publicParam : PublicParam) (tree : Tree) :
    IsQueryBoundP (dealerTree (namedOver D u) publicParam seeds tree) (ChargedOver D w) 0 := by
  unfold dealerTree
  exact isQueryBoundP_bind_zero _ _ (ofFnInOrder_isQueryBoundP_zero _ _ fun _ =>
      ofFnInOrder_isQueryBoundP_zero _ _ fun _ => namedOver_chainRowAt hn hseeds _ _ _ _) fun _ =>
    isQueryBoundP_bind_zero _ _ (ofFnInOrder_isQueryBoundP_zero _ _ fun _ =>
      isQueryBoundP_bind_zero _ _ (namedOver_F hn hseeds _) fun _ =>
        namedOver_commitmentAt D u w _ _ _ _) fun _ =>
    isQueryBoundP_bind_zero _ _ (namedOver_treeRoot _ _ _ _) fun _ => isQueryBoundP_pure _ _ _

private theorem namedOver_realTopSearch (st : Tsig.SignerState C) (b : Fin (2 ^ LAYER_HEIGHT))
    (tree : Tsig.BottomTree) (ρ : Digest) :
    IsQueryBoundP (realTopSearch (namedOver D u) st b tree ρ) (ChargedOver D w) 0 := by
  unfold realTopSearch topCodeword
  exact isQueryBoundP_bind_zero _ _ (namedOver_lanes_thInput D u w _ _ _) fun _ =>
    namedOver_findCodeword _ _ _ _ _ _ _

/-- The tree of the dealer and the pads by hidden name on the merged keys make no charged call. -/
private theorem namedOver_dealerMakeTop (hn : C.n ≤ 32) (st : Tsig.SignerState C) (hst : KeysPlaced D u w st) :
    IsQueryBoundP (do
        let top ← dealerTree (namedOver D u) st.dealer.publicParam st.dealer.seeds .top
        let pads ← samplePads (C := C)
        pure (top, pads)) (ChargedOver D w) 0 := by
  have hseeds : SeedsPlaced D u w st.dealer.seeds := hst.1 ▸ seedsPlaced_mergePriv D u w
  exact isQueryBoundP_bind_zero _ _ (namedOver_dealerTree hn hseeds _ _) fun _ =>
    isQueryBoundP_bind_zero _ _ (isQueryBoundP_map_of _ (isQueryBoundP_liftM_probComp _)) fun _ =>
      isQueryBoundP_pure _ _ _

/-- The top tree of the forger with each `spare` and the pads by hidden name on the merged keys
make no charged call. -/
private theorem namedOver_forgerMakeTop (hn : C.n ≤ 32) (spare : Bool) (st : Tsig.SignerState C)
    (hst : KeysPlaced D u w st) :
    IsQueryBoundP (do
        let top ← dealerForgerTop (namedOver D u) spare st.dealer
        let pads ← samplePads (C := C)
        pure (top, pads)) (ChargedOver D w) 0 := by
  have hseeds : SeedsPlaced D u w st.dealer.seeds := hst.1 ▸ seedsPlaced_mergePriv D u w
  refine isQueryBoundP_bind_zero _ _ ?_ fun _ => isQueryBoundP_bind_zero _ _
    (isQueryBoundP_map_of _ (isQueryBoundP_liftM_probComp _)) fun _ => isQueryBoundP_pure _ _ _
  unfold dealerForgerTop forgerTop
  refine isQueryBoundP_bind_zero _ _ (isQueryBoundP_liftM_probComp _) fun _ =>
    isQueryBoundP_bind_zero _ _ (isQueryBoundP_liftM_probComp _) fun _ =>
    isQueryBoundP_bind_zero _ _ (isQueryBoundP_liftM_probComp _) fun _ => ?_
  refine isQueryBoundP_bind_zero _ _ (ofFnInOrder_isQueryBoundP_zero _ _ fun _ => ?_) fun _ => ?_
  · refine isQueryBoundP_bind_zero _ _ (namedOver_F hn hseeds _) fun _ => ?_
    cases spare
    · exact isQueryBoundP_pure _ _ _
    · exact isQueryBoundP_bind_zero _ _ (namedOver_bottomTree hn hseeds _ _ _) fun _ =>
        isQueryBoundP_pure _ _ _
  · exact isQueryBoundP_bind_zero _ _ (ofFnInOrder_isQueryBoundP_zero _ _ fun _ =>
      namedOver_commitmentAt D u w _ _ _ _) fun _ => isQueryBoundP_pure _ _ _

/-- An answer of a top session by hidden name on placed keys, with a target and a search of no
charged call, makes no charged call and keeps the dealer. -/
private theorem namedOver_topFlagAnswerOver_of (hn : C.n ≤ 32) (pads : CellPadIndex C → Digest) (top : GenTree)
    (target : Tsig.SignerState C → Fin (2 ^ LAYER_HEIGHT) → Tsig.BottomTree → Tsig.Point →
      OracleComp (DeriveOverSpec (TopX C D)) Digest)
    (search : Tsig.SignerState C → Fin (2 ^ LAYER_HEIGHT) → Tsig.BottomTree → Digest →
      OracleComp (DeriveOverSpec (TopX C D)) (Option (Randomizer × Vector (Fin CHAIN_LENGTH) V)))
    (htarget : ∀ s : Tsig.SignerState C, SeedsPlaced D u w s.dealer.seeds → ∀ b tree x,
      IsQueryBoundP (target s b tree x) (ChargedOver D w) 0)
    (hsearch : ∀ s : Tsig.SignerState C, SeedsPlaced D u w s.dealer.seeds → ∀ b tree ρ,
      IsQueryBoundP (search s b tree ρ) (ChargedOver D w) 0)
    {st : Tsig.SignerState C} (hs : SeedsPlaced D u w st.dealer.seeds)
    (hp : PairsPlaced D u w st.dealer.pairKeys) (request : TopRequest C) :
    Keeps (D := D) (w := w) st (topFlagAnswerOver (namedOver D u) D
      (idealTopPart (namedOver D u) D pads target) search top st request) := by
  have hpart : ∀ s : Tsig.SignerState C, SeedsPlaced D u w s.dealer.seeds →
      PairsPlaced D u w s.dealer.pairKeys → ∀ i J b tree x,
      IsQueryBoundP (idealTopPart (namedOver D u) D pads target s i J b tree x) (ChargedOver D w) 0 :=
    fun s hs hp _ _ _ _ _ => isQueryBoundP_bind_zero _ _ (htarget s hs _ _ _) fun _ =>
      namedOver_topSimulatedPart hn hs hp _ _ _ _ _ _
  cases request with
  | round1 i J b =>
    have hk : Keeps (D := D) (w := w) st (topAnswerWith (namedOver D u) D
        (idealTopPart (namedOver D u) D pads target) search top st (.round1 i J b)) := by
      dsimp only [topAnswerWith]
      split
      · exact keeps_pure _ rfl
      · refine keeps_bind (namedOver_bottomOnce hn hs b).1 fun y hy => ?_
        have hd := (namedOver_bottomOnce hn hs b).2 y hy
        obtain ⟨tree, s⟩ := y
        dsimp only at hd ⊢
        split
        · exact keeps_pure _ hd
        · exact keeps_bind (hpart s (hd ▸ hs) (hd ▸ hp) _ _ _ _ _) fun _ _ => keeps_pure _ hd
    dsimp only [topFlagAnswerOver]
    refine ⟨isQueryBoundP_map_of _ hk.1, fun z hz => ?_⟩
    rw [support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    exact hk.2 y hy
  | round2 i J b parts =>
    dsimp only [topFlagAnswerOver]
    split
    · exact keeps_pure _ rfl
    · refine keeps_bind (namedOver_bottomOnce hn hs b).1 fun y hy => ?_
      have hd := (namedOver_bottomOnce hn hs b).2 y hy
      obtain ⟨tree, s⟩ := y
      dsimp only at hd ⊢
      split
      · exact keeps_pure _ hd
      · have he : ∀ tree x, IsQueryBoundP (idealTopPart (namedOver D u) D pads target s i J b tree x)
            (ChargedOver D w) 0 := fun _ _ => hpart s (hd ▸ hs) (hd ▸ hp) _ _ _ _ _
        exact keeps_bind (namedOver_F hn (hd ▸ hs) _) fun _ _ =>
          keeps_bind (namedOver_bindingEventOver (he _) _ _ _ _ _ _ _) fun _ _ =>
          keeps_bind (namedOver_topSignRound2 (he _) (fun _ => hsearch s (hd ▸ hs) _ _ _)
            _ _ _ _ _ _) fun _ _ => keeps_pure _ hd

/-- The top sessions by hidden name on the merged keys, with a target and a search of no charged
call, make no charged call and keep the merged keys. -/
private theorem namedOver_topSessions_of (hn : C.n ≤ 32) (pads : CellPadIndex C → Digest) (top : GenTree)
    (target : Tsig.SignerState C → Fin (2 ^ LAYER_HEIGHT) → Tsig.BottomTree → Tsig.Point →
      OracleComp (DeriveOverSpec (TopX C D)) Digest)
    (search : Tsig.SignerState C → Fin (2 ^ LAYER_HEIGHT) → Tsig.BottomTree → Digest →
      OracleComp (DeriveOverSpec (TopX C D)) (Option (Randomizer × Vector (Fin CHAIN_LENGTH) V)))
    (htarget : ∀ s : Tsig.SignerState C, SeedsPlaced D u w s.dealer.seeds → ∀ b tree x,
      IsQueryBoundP (target s b tree x) (ChargedOver D w) 0)
    (hsearch : ∀ s : Tsig.SignerState C, SeedsPlaced D u w s.dealer.seeds → ∀ b tree ρ,
      IsQueryBoundP (search s b tree ρ) (ChargedOver D w) 0)
    (st : Tsig.SignerState C) (hst : KeysPlaced D u w st) (request : TopRequest C) :
    IsQueryBoundP (topFlagAnswerOver (namedOver D u) D (idealTopPart (namedOver D u) D pads target)
        search top st request) (ChargedOver D w) 0 ∧
      ∀ z ∈ support (topFlagAnswerOver (namedOver D u) D (idealTopPart (namedOver D u) D pads target)
        search top st request), KeysPlaced D u w z.2 := by
  have hs : SeedsPlaced D u w st.dealer.seeds := hst.1 ▸ seedsPlaced_mergePriv D u w
  have hp : PairsPlaced D u w st.dealer.pairKeys := hst.2 ▸ pairsPlaced_mergePriv D u w
  have hk := namedOver_topFlagAnswerOver_of hn pads top target search htarget hsearch hs hp request
  exact ⟨hk.1, fun z hz => (keysPlaced_iff_dealer (hk.2 z hz)).2 hst⟩

variable {σ : Type} {outer : QueryImpl (DeriveOverSpec (TopX C D)) (StateT σ ProbComp)}
  {log : σ → List HashInput} {Extra : HashInput → Prop}

/-- **The run invariant of the named body of `partsFlagGame`.** -/
theorem partsCallBodyOver_listed (hn : C.n ≤ 32) (houter : LogsCharged D w outer log Extra)
    (B : TopForger HashSpec C) (publicParam : BitVec 128) (s₀ : σ) :
    ∀ z ∈ support ((simulateQ outer (partsCallBodyOver (namedOver D u) D forgerOver B publicParam
        (mergePriv D w (placePriv D u)).term (mergePriv D w (placePriv D u)).pair)).run s₀),
      ListedOrExtra Extra (log s₀) z.1.2.2.1 (log z.2) :=
  flagCallBodyOver_listed houter _ _ _ B publicParam _ _ (KeysPlaced D u w)
    (namedOver_topTree hn publicParam) (fun _ => ⟨rfl, rfl⟩)
    (fun st hst => namedOver_dealerMakeTop hn st hst)
    (fun st hst => namedOver_corruptCoalition st hst)
    (fun request st hst => namedOver_staticOperators hn request st hst)
    (fun pads top st hst request => namedOver_topSessions_of hn pads top _ _
      (fun _ hs _ _ x => namedOver_F hn hs x) (fun _ _ _ _ _ => namedOver_realTopSearch _ _ _ _)
      st hst request)
    (fun out st x hst => namedOver_checkForgery hn out st hst x) s₀

/-- **The run invariant of the named body of `searchFlagGame`.** -/
theorem searchCallBodyOver_listed (hn : C.n ≤ 32) (houter : LogsCharged D w outer log Extra)
    (B : TopForger HashSpec C) (publicParam : BitVec 128) (s₀ : σ) :
    ∀ z ∈ support ((simulateQ outer (searchCallBodyOver (namedOver D u) D forgerOver B publicParam
        (mergePriv D w (placePriv D u)).term (mergePriv D w (placePriv D u)).pair)).run s₀),
      ListedOrExtra Extra (log s₀) z.1.2.2.1 (log z.2) :=
  flagCallBodyOver_listed houter _ _ _ B publicParam _ _ (KeysPlaced D u w)
    (namedOver_topTree hn publicParam) (fun _ => ⟨rfl, rfl⟩)
    (fun st hst => namedOver_dealerMakeTop hn st hst)
    (fun st hst => namedOver_corruptCoalition st hst)
    (fun request st hst => namedOver_staticOperators hn request st hst)
    (fun pads top st hst request => namedOver_topSessions_of hn pads top _ _
      (fun _ hs _ _ x => namedOver_F hn hs x) (fun _ hs _ _ _ => namedOver_dealerSearch hn hs _ _ _)
      st hst request)
    (fun out st x hst => namedOver_checkForgery hn out st hst x) s₀

/-- **The run invariant of the named body of `rowsFlagGame`.** -/
theorem rowsCallBodyOver_listed (hn : C.n ≤ 32) (houter : LogsCharged D w outer log Extra)
    (B : TopForger HashSpec C) (spare : Bool) (publicParam : BitVec 128) (s₀ : σ) :
    ∀ z ∈ support ((simulateQ outer (rowsCallBodyOver (namedOver D u) D forgerOver B spare publicParam
        (mergePriv D w (placePriv D u)).term (mergePriv D w (placePriv D u)).pair)).run s₀),
      ListedOrExtra Extra (log s₀) z.1.2.2.1 (log z.2) :=
  flagCallBodyOver_listed houter _ _ _ B publicParam _ _ (KeysPlaced D u w)
    (namedOver_topTree hn publicParam) (fun _ => ⟨rfl, rfl⟩)
    (fun st hst => namedOver_forgerMakeTop hn spare st hst)
    (fun st hst => namedOver_corruptCoalition st hst)
    (fun request st hst => namedOver_staticOperators hn request st hst)
    (fun pads top st hst request => namedOver_topSessions_of hn pads top _ _
      (fun _ hs _ _ x => namedOver_signatureTarget hn hs top _ _ x)
      (fun _ hs _ _ _ => namedOver_dealerSearch hn hs _ _ _) st hst request)
    (fun out st x hst => namedOver_checkForgery hn out st hst x) s₀

end ThresholdLeanXmss.Dkg.TreeGeneration
