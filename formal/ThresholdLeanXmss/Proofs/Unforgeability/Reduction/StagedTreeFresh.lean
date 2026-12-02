module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedTree

/-!
# The tree of the staged hop, the first build

A first build draws one slice on the left side (`leftRun_bottom_fresh`) and the pads on the right
side (`rightRun_treeR_fresh`). The coupling takes the slice of the left result as the pads of the
right side (`bottom_fresh`). With `bottom_saved` this gives `bottomContract`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.StagedTreeProof

open OracleComp OracleSpec ENNReal
open OracleComp.ProgramLogic.Relational
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open LeanXmssStaged (AnswerA PublicKeyA StateA IdealKey TreeData)
open ThresholdLeanXmss.Tprf ThresholdLeanXmss.Reduction.StagedRun ThresholdLeanXmss.Reduction.StagedCoupling
open Tsig (BottomTree)

variable {C : Committee}

attribute [local irreducible] MonadAttach.support LAYER_HEIGHT

/-- The answer of `treeR` for the reply of the staged signer and the pads `g`. -/
def drawTree (pk : PublicKeyA) (b : Fin (2 ^ LAYER_HEIGHT)) : Option AnswerA → PadSlice → Option (BottomTree × Digest)
  | some (.tree data), g => some (treeAnswer pk b data g)
  | _, _ => none

/-- The slice of bottom tree `b` in a result of the left side. -/
def sliceOf (b : Fin (2 ^ LAYER_HEIGHT)) (a : Option BottomTree × LeftWorld C) : PadSlice :=
  (a.2.table.rows b).getD fun _ => 0

theorem treeDraw_bind {β : Type} (pk : PublicKeyA) (b : Fin (2 ^ LAYER_HEIGHT)) (reply : Option AnswerA)
    (k : Option (BottomTree × Digest) → ProbComp β) :
    (($ᵗ PadSlice) >>= fun g => k (drawTree pk b reply g)) =ᵈ (treeDraw pk b reply >>= k) := by
  rcases reply with _ | ⟨data | _ | _ | _⟩
  case some.tree =>
    simp only [treeDraw, drawTree, bind_map_left]
    exact EvalDistEq.refl _
  all_goals
    simp only [treeDraw, drawTree, pure_bind]
    exact EvalDistEq.bind_const _ _

theorem drawTree_fst (pk : PublicKeyA) (b : Fin (2 ^ LAYER_HEIGHT)) (reply : Option AnswerA) (g : PadSlice) :
    (drawTree pk b reply g).map Prod.fst = replyTree pk b g reply := by
  rcases reply with _ | ⟨data | _ | _ | _⟩ <;> rfl

theorem drawTree_some {pk : PublicKeyA} {b : Fin (2 ^ LAYER_HEIGHT)} {reply : Option AnswerA} {g : PadSlice}
    {kept : BottomTree × Digest} (h : drawTree pk b reply g = some kept) :
    ∃ data, reply = some (.tree data) ∧ kept = treeAnswer pk b data g := by
  rcases reply with _ | ⟨data | _ | _ | _⟩ <;> cases h
  exact ⟨data, rfl, rfl⟩

/-- The top seed of a reply `tree b` of the staged signer is the seed of the key. -/
theorem reply_seed {answers : Answers} {w : StagedRun.World C} {initial : StateA} (b : Fin (2 ^ LAYER_HEIGHT))
    (hagree : w.cache.AgreesWithFn answers) (hfam : LeanXmssStaged.CappedChain.KeyFamily w.cache initial w.signer)
    {data : TreeData} (h : (requestValue answers w (.tree b)).1 = some (.tree data)) :
    data.topSeed = w.signer.key.seed .top (UInt32.ofNat b.val) := by
  have hreply : (requestValue answers w (.tree b)).1 = evalWithAnswerFn answers (LeanXmssStaged.CappedChain.treeReply
      w.signer.key b (evalWithAnswerFn answers (Internal.cacheTreeWith Unforgeability.H
        (w.signer.key.prf Unforgeability.H) w.signer.secretKey b.val))) := by
    unfold requestValue
    rw [LeanXmssStaged.CappedChain.answerA_tree_eq]
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    rw [fetch_eval hagree hfam.2.2.2]
  rw [hreply] at h
  generalize evalWithAnswerFn answers (Internal.cacheTreeWith Unforgeability.H
    (w.signer.key.prf Unforgeability.H) w.signer.secretKey b.val) = T at h
  cases htop : T.top with
  | error err =>
    rw [reply_error answers w.signer.key b T err htop] at h
    cases h
  | ok top =>
    rw [reply_ok answers w.signer.key b T top htop] at h
    injection h with h
    injection h with h
    exact (congrArg TreeData.topSeed h).symm

/-- In the first build, the left side draws the slice of tree `b` at its first read, and the right
side draws the pads of tree `b` after the reply of the staged signer. The coupling takes one draw
for the two, and the two trees are equal by `keyTree`. -/
theorem bottom_fresh
    (hfixed : ∀ (a : Answers) (k : IdealKey) (pk : PublicKeyA) (i : StateA),
      KeygenUnder a k pk i →
      pk.publicKey.publicParam = k.publicParam ∧
      (∀ e : LeafIndex, pk.commitments[e.toNat]? =
        some (evalWithAnswerFn a
          (LeanXmssStaged.commitment Unforgeability.H k.publicParam e (k.seed .bottom e)))) ∧
      ∀ h : Tsig.Hash C Id,
        (∀ x, h.lanes x = evalWithAnswerFn a (Unforgeability.H x)) →
        Tsig.dealerPrf h (dealerOf pk) = k.prf h.lanes →
        Tsig.RelatedKey h (dealerOf pk) (ReplayFacts.coldKey i.secretKey))
    {answers : Answers} {pk : PublicKeyA} {b : Fin (2 ^ LAYER_HEIGHT)} {s : LeftWorld C} {w : StagedRun.World C}
    (hrel : Rel (hopInduction C) answers pk s w) (htree : w.r.trees b = none) :
    RelTriple (leftRun answers (bottomMonitored b) s) (rightRun answers (treeR pk b) w) fun x y =>
      x.1 = y.1.map Prod.fst ∧ Rel (hopInduction C) answers pk x.2 y.2 := by
  obtain ⟨⟨hsh, hs⟩, hsy, hin, hinv⟩ := hrel
  have hltree : s.monitor.signer.trees b = none := by rw [hsh.trees b, htree]; rfl
  have hseeds : s.monitor.signer.dealer.seeds = valueSeeds C := by rw [hsh.dealer]; rfl
  have hleft := leftRun_bottom_fresh answers b s hltree (hsh.fresh b htree) hs hseeds
  obtain ⟨c', -, hright⟩ := rightRun_treeR_fresh answers pk b w hin.agrees htree
  obtain ⟨initial, hkeygen, hfam⟩ := hin.family
  obtain ⟨hP, hcomm, hrelK⟩ := hfixed answers w.signer.key pk initial hkeygen
  have hval : ∀ g, leftTree answers b s g = replyTree pk b g (requestValue answers w (.tree b)).1 := fun g => by
    have hprf : Tsig.dealerPrf (keyHash answers g s.table) (dealerOf (C := C) pk) =
        w.signer.key.prf (keyHash (C := C) answers g s.table).lanes := by
      rw [← hsh.key]
      exact keyHash_prf answers g s.table pk (hP.trans (congrArg _ hsh.key.symm))
    rw [leftTree, hsh.dealer]
    exact keyTree answers pk b g s.table w initial hsh.key hin.agrees hfam hP hcomm
      (hrelK _ (keyHash_lanes answers g s.table) hprf)
  have hseed := fun data => reply_seed (answers := answers) b hin.agrees hfam (data := data)
  generalize (requestValue answers w (.tree b)).1 = reply at hval hright hseed
  -- The left results, each with its slice.
  have hsuppL : ∀ a ∈ support (leftRun answers (bottomMonitored b) s), ∃ g, sliceOf b a = g ∧
      a.1 = leftTree answers b s g ∧ a.2.monitor = savedMonitor s.monitor b (leftTree answers b s g) ∧
      a.2.ideal = withSlice b g s.ideal := by
    intro a ha
    have hmem : (a.1, a.2.monitor, a.2.ideal) ∈
        support ((fun z => (z.1, z.2.monitor, z.2.ideal)) <$> leftRun answers (bottomMonitored b) s) := by
      rw [support_map]
      exact ⟨a, ha, rfl⟩
    rw [hleft, support_map] at hmem
    obtain ⟨g, -, hg⟩ := hmem
    simp only [Prod.mk.injEq] at hg
    obtain ⟨h1, h2, h3⟩ := hg
    refine ⟨g, ?_, h1.symm, h2.symm, h3.symm⟩
    show (a.2.ideal.2.1.rows b).getD _ = g
    rw [← h3, withSlice_rows]
    rfl
  -- The slice of the left result is uniform.
  have hslice : sliceOf b <$> leftRun answers (bottomMonitored b) s = $ᵗ PadSlice := by
    have h := congrArg (fun p => (fun z : Option BottomTree × MonitorState C × IdealState C =>
      (z.2.2.2.1.rows b).getD fun _ => 0) <$> p) hleft
    simp only [Functor.map_map, withSlice_rows, Option.getD_some, id_map'] at h
    exact h
  have hgraph : RelTriple (leftRun answers (bottomMonitored b) s) ($ᵗ PadSlice) fun a g => sliceOf b a = g := by
    have h := relTriple_map (R := fun a g => sliceOf b a = g) (f := id) (g := sliceOf b)
      (relTriple_refl_of_mem_support (leftRun answers (bottomMonitored b) s) fun _ _ => rfl)
    rwa [id_map, hslice] at h
  have hcouple : RelTriple (leftRun answers (bottomMonitored b) s) (rightRun answers (treeR pk b) w)
      fun a y => y.1 = drawTree pk b reply (sliceOf b a) := by
    rw [hright, ← id_map (leftRun answers (bottomMonitored b) s)]
    refine relTriple_of_evalDistEq_right (treeDraw_bind pk b reply _) ?_
    simp only [bind_pure_comp]
    exact relTriple_map (relTriple_post_mono hgraph fun a g h => by subst h; rfl)
  refine relTriple_post_mono (relTriple_and_support hcouple) fun a y ⟨hy, ha, hyR⟩ => ?_
  obtain ⟨hin', hinv', hst, hslot, hkey⟩ := inner_treeR hin hinv hyR
  have hr : y.2.r = { w.r with trees := Function.update w.r.trees b (some y.1) } := by
    rcases hst with h | ⟨-, h⟩
    · rw [h, htree] at hslot
      cases hslot
    · exact h
  have hagree := leftRun_agrees _ hs ha
  obtain ⟨g, hg, h1, h2, h3⟩ := hsuppL a ha
  rw [hg] at hy
  obtain ⟨t, ⟨mon, ideal, cache⟩⟩ := a
  obtain ⟨tree, ⟨r, signer, log, cache'⟩⟩ := y
  dsimp only at h1 h2 h3 hy hr hkey hagree hin' hinv' ⊢
  subst h1 h2 h3 hy hr
  have htreeEq : leftTree answers b s g = (drawTree pk b reply g).map Prod.fst := by
    rw [hval, drawTree_fst]
  refine ⟨by rw [htreeEq], ⟨⟨hsh.key.trans hkey.symm, hsh.dealer, hsh.bound, fun b' => ?_, fun b' kept seed h => ?_,
    fun b' kept seed h => ?_, fun b' h => ?_, fun e seed h => hkey ▸ hsh.openings e seed h⟩, hagree⟩,
    ⟨hsy.sim, hsy.log, hsy.guard, hsy.operatorLog, hsy.stop⟩, hin', hinv'⟩
  · by_cases hb : b' = b
    · subst hb
      simp only [savedMonitor, Function.update_self, htreeEq]
      rfl
    · simp only [savedMonitor, Function.update_of_ne hb]
      exact hsh.trees b'
  · rw [hkey]
    by_cases hb : b' = b
    · subst hb
      simp only [Function.update_self, Option.some.injEq] at h
      obtain ⟨data, hreply, hkept⟩ := drawTree_some h
      rw [show seed = data.topSeed from congrArg Prod.snd hkept]
      exact hseed data hreply
    · simp only [Function.update_of_ne hb] at h
      exact hsh.topSeed b' kept seed h
  · by_cases hb : b' = b
    · subst hb
      simp only [Function.update_self, Option.some.injEq] at h
      obtain ⟨data, -, hkept⟩ := drawTree_some h
      refine ⟨g, withSlice_rows b' g s.ideal, fun k i => ?_⟩
      rw [show kept = (treeAnswer pk b' data g).1 from congrArg Prod.fst hkept]
      simp only [treeAnswer, Fin.getElem_fin, Vector.getElem_ofFn, and_self]
    · simp only [Function.update_of_ne hb] at h
      obtain ⟨slice, hrows, hpads⟩ := hsh.pads b' kept seed h
      refine ⟨slice, ?_, hpads⟩
      simp only [withSlice, Function.update_of_ne hb]
      exact hrows
  · have hb : b' ≠ b := by
      rintro rfl
      simp at h
    simp only [Function.update_of_ne hb] at h
    simp only [withSlice, Function.update_of_ne hb]
    exact hsh.fresh b' h

/-- `BottomContract` for the invariant of the pending-query induction, from the fixed-key
calculation. -/
theorem bottomContract
    (hfixed : ∀ (a : Answers) (k : IdealKey) (pk : PublicKeyA) (i : StateA),
      KeygenUnder a k pk i →
      pk.publicKey.publicParam = k.publicParam ∧
      (∀ e : LeafIndex, pk.commitments[e.toNat]? =
        some (evalWithAnswerFn a
          (LeanXmssStaged.commitment Unforgeability.H k.publicParam e (k.seed .bottom e)))) ∧
      ∀ h : Tsig.Hash C Id,
        (∀ x, h.lanes x = evalWithAnswerFn a (Unforgeability.H x)) →
        Tsig.dealerPrf h (dealerOf pk) = k.prf h.lanes →
        Tsig.RelatedKey h (dealerOf pk) (ReplayFacts.coldKey i.secretKey)) :
    BottomContract (hopInduction C) := by
  intro answers pk b s w hrel
  cases htree : w.r.trees b with
  | some kept => exact bottom_saved hrel kept htree
  | none => exact bottom_fresh hfixed hrel htree

end ThresholdLeanXmss.Reduction.StagedTreeProof
