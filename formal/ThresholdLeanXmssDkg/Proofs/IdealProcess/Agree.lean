module

public import ThresholdLeanXmssDkg.Proofs.IdealProcess.Sign

/-!
# Agreement of signing requests on dealer keys

When the held trees and opened values are settled, signing on held keys and signing with the
dealer give the same law for bottom-tree builds and signing requests.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open OracleComp OracleSpec ENNReal

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} {ι : Type} [DecidableEq ι] {hs : OracleSpec ι}
  [∀ t, SampleableType (hs.Range t)]

section Rest

variable (H : Tsig.Hash C (OracleComp (unifSpec + StreamWorld hs C))) (publicParam : PublicParam)
  (b : Fin (2 ^ LAYER_HEIGHT)) (gen : GenTree)

/-- The path of top key `b` after the top signature in `topSignedAfter`. -/
private def topSignedRest (top : GenTree) :
    Option (Randomizer × Vector Digest V) →
      OracleComp (unifSpec + StreamWorld hs C) (Option Tsig.BottomTree)
  | none => pure none
  | some (randomizer, chainValues) => do
      let path ← Tsig.treePath H publicParam .top top.ends b.val
      return some (gen.toBottom ⟨randomizer, chainValues, path⟩)

/-- The path of top key `b` and the root check after the one-time signature in
`bottomTreeAfter`. -/
private def bottomTreeRest (top : Tsig.TopTree) :
    Option (Randomizer × Vector Digest V) →
      OracleComp (unifSpec + StreamWorld hs C) (Option Tsig.BottomTree)
  | none => pure none
  | some (randomizer, chainValues) => do
      let path ← Tsig.treePath H publicParam .top top.ends b.val
      let signature : LayerSignature := ⟨randomizer, chainValues, path⟩
      let topRoot ← layerRoot H.lanes publicParam .top b.val gen.root.toArray signature
      if topRoot ≠ some top.root then return none
      return some (gen.toBottom signature)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
private theorem topSignedAfter_eq (seeds : C.Term → Seed) (top : GenTree) :
    topSignedAfter H publicParam seeds top b gen =
      topLayerSign H publicParam seeds top b gen.root >>= topSignedRest H publicParam b gen top := by
  unfold topSignedAfter
  congr 1
  funext signature
  rcases signature with _ | ⟨randomizer, chainValues⟩ <;> rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
private theorem bottomTreeAfter_eq (seeds : C.Term → Seed) (top : Tsig.TopTree) :
    bottomTreeAfter H publicParam seeds top b gen =
      otsSign H.lanes publicParam (Tsig.thresholdPrf H seeds) .top (topKey b) gen.root.toArray >>=
        bottomTreeRest H publicParam b gen top := by
  unfold bottomTreeAfter
  congr 1
  funext signature
  rcases signature with _ | ⟨randomizer, chainValues⟩ <;> rfl

end Rest

/-- When the dealer's top tree is settled, the top signature on held keys and the dealer's top
signature with its root check have the same law. -/
private theorem topSignAfterAgrees (aes : Aes) : TopSignAfterAgrees (C := C) aes := by
  intro D publicParam seeds top gen b β k w q hw
  have hq : ∀ x, AllQueriesSatisfy ((hiddenHash (romHash C aes) D).toHash.lanes x)
      (IsWorldHash HashSpec C) := liftedHash_lanesQ aes
  set H := (hiddenHash (romHash C aes) D).toHash with hH
  obtain ⟨hrows, hcoms, -⟩ := Settled.dealerTree_inv H publicParam seeds hw
  obtain ⟨ρ, hρ, hcom⟩ := hcoms b
  choose f₀ f₁ f₂ y₁ y₂ y₃ hf₀ hf₁ hf₂ hy₁ hy₂ hy₃ hrow using fun l =>
    Settled.chainRowAt_inv H publicParam seeds (hrows b l)
  let y : Fin V → ℕ → Digest := fun l mu => match mu with
    | 0 => f₀ l
    | 1 => y₁ l
    | 2 => y₂ l
    | _ => y₃ l
  have steps : ∀ (w' : World HashSpec C), w ≤ w' → ∀ l (k : Fin (CHAIN_LENGTH - 1)),
      Settled w' (chainStep H.lanes publicParam .top (topKey b) l k (y l k)) (y l (k.val + 1)) := by
    intro w' hw' l k
    obtain ⟨k, hk⟩ := k
    have h3 : k < 3 := hk
    interval_cases k
    · exact (hy₁ l).mono hw'
    · exact (hy₂ l).mono hw'
    · exact (hy₃ l).mono hw'
  obtain ⟨leaf, pi, hleaf, hpath, hpath', hfold⟩ := Settled.fold_treePath_top H publicParam seeds hw b
  have left := topLayerSign_lawEq_topSearch H publicParam seeds top b gen.root ρ β
    (fun s => topSignedRest H publicParam b gen top s >>= k) w q ⟨hρ, hcom⟩
  have right := otsSign_lawEq_topSearch H publicParam seeds b gen.root.toArray ρ β
    (fun s => bottomTreeRest H publicParam b gen top.toTop s >>= k) w q hρ
  rw [topSignedAfter_eq, bottomTreeAfter_eq, bind_assoc, bind_assoc, left, right, bind_assoc,
    bind_assoc]
  refine prEvent_law_bind_congr_support _ _ _ w q fun p hp => ?_
  obtain ⟨found, w₁⟩ := p
  have hw₁ : w ≤ w₁ := run_support_le _ _ _ hp
  rcases found with _ | ⟨randomizer, x⟩
  · simp [topOpenAfter, otsOpenAfter, topSignedRest, bottomTreeRest]
  have test : Settled w₁ ((hashTrials H.lanes (thInput publicParam (.msg .top (topKey b))
      gen.root.toArray)).codeword randomizer) (some x) := by
    unfold topSearch at hp
    rw [simulateQ_bind, StateT.run_bind] at hp
    obtain ⟨p₀, -, hp⟩ := (mem_support_bind_iff _ _ _).1 hp
    refine Settled.test_of_findFirst _ _ (fun r => ?_) _ _ _ _ hp randomizer x rfl
    simp only [hashTrials, map_eq_bind_pure_comp, bind_assoc, pure_bind]
    exact allQueriesSatisfy_bind (hq _) fun _ => allQueriesSatisfy_pure _ _
  have chainValues := determined_topOpenAfter H seeds top b randomizer x y f₁ f₂
    (fun l => (hf₀ l).mono hw₁) (fun l => (hf₁ l).mono hw₁) (fun l => (hf₂ l).mono hw₁) hrow
  have chainValues' := determined_otsOpenAfter H seeds publicParam b randomizer x y
    (fun l => (hf₀ l).mono hw₁) (steps w₁ hw₁)
  have hleft : Determined w₁ (topOpenAfter H seeds top b (some (randomizer, x)) >>=
      topSignedRest H publicParam b gen top)
      (some (gen.toBottom ⟨randomizer, Vector.ofFn fun l => y l x[l].val, pi⟩)) :=
    chainValues.bind ((Determined.of_settled (hpath.mono hw₁)).bind (Determined.pure w₁ _))
  have hroot := determined_layerRoot H publicParam top b gen.root.toArray randomizer x y
    (steps w₁ hw₁) (fun l => by rw [hrow l]; rfl) test leaf pi (hleaf.mono hw₁) (hfold.mono hw₁)
  have hright : Determined w₁ (otsOpenAfter H publicParam seeds b (some (randomizer, x)) >>=
      bottomTreeRest H publicParam b gen top.toTop)
      (some (gen.toBottom ⟨randomizer, Vector.ofFn fun l => y l x[l].val, pi⟩)) := by
    refine chainValues'.bind ((Determined.of_settled (hpath'.mono hw₁)).bind (hroot.bind ?_))
    simp only [GenTree.toTop, ne_eq, not_true_eq_false, ite_false]
    exact Determined.pure w₁ _
  rw [← bind_assoc, ← bind_assoc, prEvent_law_bind_of_determined hleft,
    prEvent_law_bind_of_determined hright]

/-- On dealer keys with settled held trees, the first bottom-tree build by `signAux` has the
law of `Tsig.bottomOnce`. -/
private theorem bottomBuildAgrees (aes : Aes) : BottomBuildAgrees (C := C) aes :=
  bottomBuildAgrees_of_topSignAfter aes (topSignAfterAgrees aes)

private theorem lawEq_of_settled_exists {good : World hs C → Prop} {α γ : Type}
    {oa ob : OracleComp (unifSpec + StreamWorld hs C) α} (S : γ → World hs C → Prop)
    (exists_ : ∀ w, good w → ∃ c, S c w) (h : ∀ c, LawEq (fun w => good w ∧ S c w) oa ob) :
    LawEq good oa ob := fun β k w q hw => by
  obtain ⟨c, hc⟩ := exists_ w hw
  exact h c β k w q ⟨hw, hc⟩

/-- On the held keys of the dealer, before the first build of bottom tree `b`, the answer of
`signAux` and the answer of the dealer have one law in each context, in each world in which
the held trees are settled values of `dealerTree` on the values of the dealer. -/
private theorem treeAnswer_lawEq (aes : Aes) (D : Coalition C) (held : Held C) (stD : Tsig.SignerState C)
    (st : SignState C) (b : Fin (2 ^ LAYER_HEIGHT)) (top gen : GenTree)
    (hkeys : ∀ i, i ∉ D.1 → held.keys i = some (stD.dealer.keys i))
    (hseeds : gameSeeds D held.keys = stD.dealer.seeds)
    (hparam : heldParam D held.public = some stD.dealer.publicParam)
    (heldTop : heldTree D held.public .top = some top)
    (heldBottom : heldTree D held.public (.bottom b) = some gen) (htop : top.toTop = stD.dealer.top)
    (miss : st.trees b = none) :
    LawEq (fun w =>
        Settled w (dealerTree (hiddenHash (romHash C aes) D).toHash stD.dealer.publicParam
          stD.dealer.seeds .top) top ∧
        Settled w (dealerTree (hiddenHash (romHash C aes) D).toHash stD.dealer.publicParam
          stD.dealer.seeds (.bottom b)) gen)
      ((fun r => (r.1, dealerStateOf stD r.2)) <$>
        simulateQ (keyImpl (hiddenHash (romHash C aes) D).toHash held)
          (signRequestAnswer (hiddenHash (romHash C aes) D).toHash.lanes D held.public st (.tree b)))
      (Tsig.answer (hiddenHash (romHash C aes) D).toHash (dealerStateOf stD st) (.tree b)) := by
  set H := (hiddenHash (romHash C aes) D).toHash with hH
  have holders : ∀ T, (honestHolder D held.public T).isSome :=
    honestHolder_isSome D held.public fun i hi => by simp [Held.public, hkeys i hi]
  have dmiss : (dealerStateOf stD st).trees b = none := by simp [dealerStateOf, miss]
  let after : Option Tsig.BottomTree → Tsig.SignerState C := fun tree =>
    { dealerStateOf stD st with
      trees := Function.update (dealerStateOf stD st).trees b (some tree) }
  refine lawEq_of_settled_exists (fun ρ w =>
      Settled w (Tsig.F H stD.dealer.seeds (.randomizer .top (topKey b))) ρ)
    (fun w hw => by
      obtain ⟨-, hcoms, -⟩ := Settled.dealerTree_inv H stD.dealer.publicParam stD.dealer.seeds hw.1
      obtain ⟨ρ, hρ, -⟩ := hcoms b
      exact ⟨ρ, hρ⟩) fun ρ => ?_
  let good : World HashSpec C → Prop := fun w =>
    (Settled w (dealerTree H stD.dealer.publicParam stD.dealer.seeds .top) top ∧
      Settled w (dealerTree H stD.dealer.publicParam stD.dealer.seeds (.bottom b)) gen) ∧
      Settled w (Tsig.F H stD.dealer.seeds (.randomizer .top (topKey b))) ρ
  have up : ∀ w w', good w → w ≤ w' → good w' :=
    fun w w' h hw => ⟨⟨h.1.1.mono hw, h.1.2.mono hw⟩, h.2.mono hw⟩
  -- `signAux` keeps the settled randomizer with the top signature.
  have left : LawEq good
      ((fun r : Option (Tsig.BottomTree × Digest) × SignState C => (r.1, dealerStateOf stD r.2)) <$>
        simulateQ (keyImpl H held) (signBottomOnce H.lanes D held.public st b))
      (topSignedAfter H stD.dealer.publicParam stD.dealer.seeds top b gen >>= fun tree =>
        pure (tree.map (·, ρ), after tree)) := by
    rw [simulateQ_signBottomOnce H held D holders st b stD.dealer.publicParam top gen miss hparam
      heldTop heldBottom, hseeds, topSignedAfter_eq]
    simp only [map_bind, bind_assoc]
    refine LawEq.bind up (LawEq.refl _ _) fun signature => ?_
    rcases signature with _ | ⟨randomizer, chainValues⟩
    · refine LawEq.of_eq ?_
      simp [topSignedRest, dealerStateOf_update, after]
    · simp only [pure_bind, map_bind, map_pure]
      refine LawEq.trans (LawEq.bind_settled (fun w hw => hw.2) _) (LawEq.of_eq ?_)
      simp [topSignedRest, dealerStateOf_update, after]
  -- The dealer reads the same settled randomizer after building the tree.
  have right : LawEq good
      (Tsig.answer H (dealerStateOf stD st) (.tree b))
      (bottomTreeAfter H stD.dealer.publicParam stD.dealer.seeds stD.dealer.top b gen >>= fun tree =>
        pure (tree.map (·, ρ), after tree)) := by
    unfold Tsig.answer
    refine LawEq.trans (LawEq.bind_left (lawEq_of_imp (bottomOnce_lawEq_of_settled H
      (dealerStateOf stD st) b gen dmiss (fun w hw => hw.2)) fun w hw => hw.1) _) ?_
    simp only [bind_assoc, pure_bind]
    refine LawEq.bind up (LawEq.refl _ _) fun tree => ?_
    rcases tree with _ | tree
    · exact LawEq.of_eq (by simp [after, dealerStateOf])
    · refine LawEq.trans (LawEq.bind_settled (fun w hw => hw.2) _) (LawEq.of_eq ?_)
      simp [after, dealerStateOf]
  have middle := LawEq.bind_left (lawEq_of_imp (topSignAfterAgrees aes D stD.dealer.publicParam
    stD.dealer.seeds top gen b) (good := good) fun w hw => hw.1.1) fun tree =>
      (pure (tree.map (·, ρ), after tree) :
        OracleComp (unifSpec + StreamWorld HashSpec C) (Option (Tsig.BottomTree × Digest) × _))
  rw [htop] at middle
  exact left.trans (middle.trans (lawEq_symm right))

/-- The answer of `signAux` and the answer of the dealer have one law in each context, in each
world in which the opened value `ρ` that `signAux` keeps is the settled value `F(A_rnd(top,
b))` of the dealer. -/
private theorem treeAnswer_lawEq_of_cached (aes : Aes) (D : Coalition C) (held : Held C)
    (stD : Tsig.SignerState C) (st : SignState C) (b : Fin (2 ^ LAYER_HEIGHT))
    (tree : Option (Tsig.BottomTree × Digest)) (cached : st.trees b = some tree) :
    LawEq (fun w => ∀ t ρ, tree = some (t, ρ) →
        Settled w (Tsig.F (hiddenHash (romHash C aes) D).toHash stD.dealer.seeds
          (.randomizer .top (topKey b))) ρ)
      ((fun r => (r.1, dealerStateOf stD r.2)) <$>
        simulateQ (keyImpl (hiddenHash (romHash C aes) D).toHash held)
          (signRequestAnswer (hiddenHash (romHash C aes) D).toHash.lanes D held.public st (.tree b)))
      (Tsig.answer (hiddenHash (romHash C aes) D).toHash (dealerStateOf stD st) (.tree b)) := by
  have hD : (dealerStateOf stD st).trees b = some (tree.map Prod.fst) := by
    simp [dealerStateOf, cached]
  have e : signRequestAnswer (hiddenHash (romHash C aes) D).toHash.lanes D held.public st (.tree b) =
      (pure (tree, st) : OracleComp (unifSpec + StreamWorld HashSpec C + KeySpec C)
        (Tsig.OperatorSpec C (.tree b) × SignState C)) := by
    show signBottomOnce _ D held.public st b = _
    simp only [signBottomOnce, cached]
    rfl
  rw [e, simulateQ_pure, map_pure]
  rcases tree with _ | ⟨t, ρ⟩
  · refine LawEq.of_eq ?_
    simp only [Tsig.answer, Tsig.bottomOnce, hD, Option.map_none, pure_bind]
  · simp only [Tsig.answer, Tsig.bottomOnce, hD, Option.map_some, pure_bind]
    exact lawEq_symm (LawEq.bind_settled (fun w hw => hw t ρ rfl) _)

/-- On the held keys of the dealer, the build of bottom tree `b` of `signAux` and the build
`Tsig.bottomOnce` of the dealer have one law in each context, before and after the first build, in
each world in which the held trees are settled values of `dealerTree` on the values of the
dealer. -/
theorem signBottomAt_lawEq_bottomOnce (aes : Aes) (D : Coalition C) (held : Held C)
    (stD : Tsig.SignerState C) (st : SignState C) (b : Fin (2 ^ LAYER_HEIGHT)) (top gen : GenTree)
    (hkeys : ∀ i, i ∉ D.1 → held.keys i = some (stD.dealer.keys i))
    (hseeds : gameSeeds D held.keys = stD.dealer.seeds)
    (hparam : heldParam D held.public = some stD.dealer.publicParam)
    (heldTop : heldTree D held.public .top = some top)
    (heldBottom : heldTree D held.public (.bottom b) = some gen)
    (htop : top.toTop = stD.dealer.top) :
    LawEq (fun w =>
        Settled w (dealerTree (hiddenHash (romHash C aes) D).toHash stD.dealer.publicParam
          stD.dealer.seeds .top) top ∧
        Settled w (dealerTree (hiddenHash (romHash C aes) D).toHash stD.dealer.publicParam
          stD.dealer.seeds (.bottom b)) gen)
      (signBottomAt (hiddenHash (romHash C aes) D).toHash held D stD st b)
      (Tsig.bottomOnce (hiddenHash (romHash C aes) D).toHash (dealerStateOf stD st) b) := by
  rcases h : st.trees b with _ | tree
  · exact bottomBuildAgrees aes D held stD st b top gen hkeys hseeds hparam heldTop heldBottom htop h
  · exact LawEq.of_eq (signBottomAt_eq_bottomOnce_of_cached _ held D stD st b tree h)

/-- When the keys are the dealer's and the trees for the leaf index are settled, the second
signing round agrees in law with the dealer's answer. -/
private theorem signRequestAnswer_round2_lawEq (aes : Aes) (D : Coalition C) (held : Held C)
    (stD : Tsig.SignerState C) (st : SignState C) (i : C.Party) (J : C.Quorum)
    (leafIndex : LeafIndex) (message : Message) (parts : C.Party → Digest) (top gen : GenTree)
    (hkeys : ∀ i, i ∉ D.1 → held.keys i = some (stD.dealer.keys i)) (corrupt : stD.corrupt = D.1)
    (hseeds : gameSeeds D held.keys = stD.dealer.seeds)
    (hparam : heldParam D held.public = some stD.dealer.publicParam)
    (heldTop : heldTree D held.public .top = some top)
    (heldBottom : heldTree D held.public (.bottom (Tsig.treeOf leafIndex)) = some gen)
    (htop : top.toTop = stD.dealer.top) :
    LawEq (fun w =>
        Settled w (dealerTree (hiddenHash (romHash C aes) D).toHash stD.dealer.publicParam
          stD.dealer.seeds .top) top ∧
        Settled w (dealerTree (hiddenHash (romHash C aes) D).toHash stD.dealer.publicParam
          stD.dealer.seeds (.bottom (Tsig.treeOf leafIndex))) gen)
      ((fun r => (r.1, dealerStateOf stD r.2)) <$>
        simulateQ (keyImpl (hiddenHash (romHash C aes) D).toHash held)
          (signRequestAnswer (hiddenHash (romHash C aes) D).toHash.lanes D held.public st
            (.round2 i J leafIndex message parts)))
      (Tsig.answer (hiddenHash (romHash C aes) D).toHash (dealerStateOf stD st)
        (.round2 i J leafIndex message parts)) := by
  rw [signRequestAnswer_round2_eq_answerRound2After _ held D stD hkeys corrupt,
    answer_round2_eq_answerRound2After]
  unfold answerRound2After
  split_ifs
  · exact LawEq.refl _ _
  · exact LawEq.bind_left (signBottomAt_lawEq_bottomOnce aes D held stD st _ top gen hkeys hseeds
      hparam heldTop heldBottom htop) _

/-- A top request on dealer keys has the law of the dealer's top request when the held trees
for that request are settled. -/
theorem topRequestAnswer_lawEq (aes : Aes) (D : Coalition C) (held : Held C)
    (stD : Tsig.SignerState C) (st : SignState C) (request : TopRequest C) (top gen : GenTree)
    (hkeys : ∀ i, i ∉ D.1 → held.keys i = some (stD.dealer.keys i))
    (hseeds : gameSeeds D held.keys = stD.dealer.seeds)
    (hparam : heldParam D held.public = some stD.dealer.publicParam)
    (heldTop : heldTree D held.public .top = some top)
    (heldBottom : heldTree D held.public (.bottom (topRequestTree request)) = some gen)
    (htop : top.toTop = stD.dealer.top) :
    LawEq (fun w =>
        Settled w (dealerTree (hiddenHash (romHash C aes) D).toHash stD.dealer.publicParam
          stD.dealer.seeds .top) top ∧
        Settled w (dealerTree (hiddenHash (romHash C aes) D).toHash stD.dealer.publicParam
          stD.dealer.seeds (.bottom (topRequestTree request))) gen)
      ((fun r => (r.1, dealerStateOf stD r.2)) <$>
        simulateQ (keyImpl (hiddenHash (romHash C aes) D).toHash held)
          (topRequestAnswer (hiddenHash (romHash C aes) D).toHash.lanes D held.public st request))
      (topAnswer (hiddenHash (romHash C aes) D).toHash D top (dealerStateOf stD st) request) := by
  rw [topRequestAnswer_eq_topAnswerAfter _ held D stD top hkeys heldTop, topAnswer_eq_topAnswerAfter]
  have build := signBottomAt_lawEq_bottomOnce aes D held stD st _ top gen hkeys hseeds hparam
    heldTop heldBottom htop
  cases request with
  | round1 i J b =>
    dsimp only [topAnswerAfter]
    split_ifs
    · exact LawEq.refl _ _
    · exact LawEq.bind_left build _
  | round2 i J b parts =>
    dsimp only [topAnswerAfter]
    split_ifs
    · exact LawEq.refl _ _
    · exact LawEq.bind_left build _

/-- **The kept opened values**. Each opened value `ρ` that the state `st` of `signAux` keeps
with bottom tree `b` is the settled value `F(A_rnd(top, b))` in the world `w`. -/
def KeptSettled (H : Tsig.Hash C (OracleComp (unifSpec + StreamWorld hs C))) (seeds : C.Term → Seed)
    (w : World hs C) (st : SignState C) : Prop :=
  ∀ b t ρ, st.trees b = some (some (t, ρ)) → Settled w (Tsig.F H seeds (.randomizer .top (topKey b))) ρ

private theorem Always.pure' {α : Type} {w : World hs C} {a : α} {P : α → Prop} (h : P a) :
    Always w (pure a : OracleComp (unifSpec + StreamWorld hs C) α) P :=
  (Always.of_determined (Determined.pure w a)).imp fun _ hx => hx ▸ h

/-- Given settled opened values and a settled dealer top tree, a bottom-tree build on the
dealer keys preserves the settled opened values. -/
private theorem always_signBottomOnce_keptSettled (H : Tsig.Hash C (OracleComp (unifSpec + StreamWorld hs C)))
    (D : Coalition C) (held : Held C) (stD : Tsig.SignerState C) (st : SignState C)
    (b : Fin (2 ^ LAYER_HEIGHT)) (top : GenTree) {w : World hs C}
    (hkeys : ∀ i, i ∉ D.1 → held.keys i = some (stD.dealer.keys i))
    (hseeds : gameSeeds D held.keys = stD.dealer.seeds)
    (hparam : heldParam D held.public = some stD.dealer.publicParam)
    (heldTop : heldTree D held.public .top = some top)
    (settledTop : Settled w (dealerTree H stD.dealer.publicParam stD.dealer.seeds .top) top)
    (kept : KeptSettled H stD.dealer.seeds w st) :
    Always w (simulateQ (keyImpl H held) (signBottomOnce H.lanes D held.public st b))
      fun r => KeptSettled H stD.dealer.seeds w r.2 := by
  rcases miss : st.trees b with _ | tree
  · rcases heldBottom : heldTree D held.public (.bottom b) with _ | gen
    · have e : signBottomOnce H.lanes D held.public st b =
          (pure (none, st) : OracleComp (unifSpec + StreamWorld hs C + KeySpec C)
            (Option (Tsig.BottomTree × Digest) × SignState C)) := by
        simp only [signBottomOnce, miss, hparam, heldTop, heldBottom]
      rw [e, simulateQ_pure]
      exact Always.pure' kept
    have holders : ∀ T, (honestHolder D held.public T).isSome :=
      honestHolder_isSome D held.public fun i hi => by simp [Held.public, hkeys i hi]
    obtain ⟨-, hcoms, -⟩ := Settled.dealerTree_inv H stD.dealer.publicParam stD.dealer.seeds settledTop
    obtain ⟨ρ₀, hρ₀, -⟩ := hcoms b
    have hρ : Settled w (Tsig.F H stD.dealer.seeds (.randomizer .top (topKey b))) ρ₀ := hρ₀
    rw [simulateQ_signBottomOnce H held D holders st b stD.dealer.publicParam top gen miss hparam
      heldTop heldBottom, hseeds]
    have final : ∀ tree : Option (Tsig.BottomTree × Digest), (∀ t ρ, tree = some (t, ρ) → ρ = ρ₀) →
        KeptSettled H stD.dealer.seeds w { st with trees := Function.update st.trees b (some tree) } :=
      fun tree htree b' t ρ h => by
        by_cases hb : b' = b
        · subst hb
          simp only [Function.update_self, Option.some.injEq] at h
          rw [htree t ρ h]
          exact hρ
        · simp only [ne_eq, hb, not_false_eq_true, Function.update_of_ne] at h
          exact kept b' t ρ h
    refine Always.bind (Always.true _ _) fun signature _ => ?_
    rcases signature with _ | ⟨randomizer, chainValues⟩
    · simp only [pure_bind]
      exact Always.pure' (final none fun _ _ h => by cases h)
    · simp only [pure_bind]
      refine Always.bind (Always.of_determined (Determined.of_settled hρ)) fun ρ hρ' => ?_
      exact Always.bind (Always.true _ _) fun path _ =>
        Always.pure' (final _ fun t ρ' h => by cases h; exact hρ')
  · have e : signBottomOnce H.lanes D held.public st b =
        (pure (tree, st) : OracleComp (unifSpec + StreamWorld hs C + KeySpec C)
          (Option (Tsig.BottomTree × Digest) × SignState C)) := by
      simp only [signBottomOnce, miss]
    rw [e, simulateQ_pure]
    exact Always.pure' kept

/-- Each request of the forgery claim to `signAux` keeps the settled opened values, on the held
keys of the dealer, from a world in which the held top tree is a settled value of `dealerTree`. -/
theorem always_signRequestAnswer_keptSettled
    (H : Tsig.Hash C (OracleComp (unifSpec + StreamWorld hs C))) (D : Coalition C) (held : Held C)
    (stD : Tsig.SignerState C) (st : SignState C) (request : Tsig.Request C) (top : GenTree)
    {w : World hs C} (hkeys : ∀ i, i ∉ D.1 → held.keys i = some (stD.dealer.keys i))
    (hseeds : gameSeeds D held.keys = stD.dealer.seeds)
    (hparam : heldParam D held.public = some stD.dealer.publicParam)
    (heldTop : heldTree D held.public .top = some top)
    (settledTop : Settled w (dealerTree H stD.dealer.publicParam stD.dealer.seeds .top) top)
    (kept : KeptSettled H stD.dealer.seeds w st) :
    Always w (simulateQ (keyImpl H held) (signRequestAnswer H.lanes D held.public st request))
      fun r => KeptSettled H stD.dealer.seeds w r.2 := by
  have build := fun b => always_signBottomOnce_keptSettled H D held stD st b top hkeys hseeds hparam
    heldTop settledTop kept
  cases request with
  | corrupt i =>
    simp only [signRequestAnswer, simulateQ_pure]
    exact Always.pure' kept
  | tree b => exact build b
  | round1 i J leafIndex message =>
    simp only [signRequestAnswer]
    split_ifs
    · rw [simulateQ_pure]
      exact Always.pure' kept
    · rw [simulateQ_bind]
      exact Always.bind (Always.true _ _) fun _ _ => by
        rw [simulateQ_pure]
        exact Always.pure' kept
  | round2 i J leafIndex message parts =>
    simp only [signRequestAnswer]
    split_ifs
    · rw [simulateQ_pure]
      exact Always.pure' kept
    · rcases held.public.publicParam i with _ | publicParam
      · simp only [simulateQ_pure]
        exact Always.pure' kept
      · simp only [simulateQ_bind]
        refine Always.bind (build _) fun r hr => ?_
        rcases r with ⟨_ | ⟨tree, ρ⟩, st'⟩
        · simp only [simulateQ_pure]
          exact Always.pure' hr
        · simp only [simulateQ_bind, simulateQ_pure]
          exact Always.bind (Always.true _ _) fun _ _ => Always.pure' hr

/-- Each top request to `signAux` keeps the settled opened values, on the held keys of the dealer,
from a world in which the held top tree is a settled value of `dealerTree`. -/
theorem always_topRequestAnswer_keptSettled
    (H : Tsig.Hash C (OracleComp (unifSpec + StreamWorld hs C))) (D : Coalition C) (held : Held C)
    (stD : Tsig.SignerState C) (st : SignState C) (request : TopRequest C) (top : GenTree)
    {w : World hs C} (hkeys : ∀ i, i ∉ D.1 → held.keys i = some (stD.dealer.keys i))
    (hseeds : gameSeeds D held.keys = stD.dealer.seeds)
    (hparam : heldParam D held.public = some stD.dealer.publicParam)
    (heldTop : heldTree D held.public .top = some top)
    (settledTop : Settled w (dealerTree H stD.dealer.publicParam stD.dealer.seeds .top) top)
    (kept : KeptSettled H stD.dealer.seeds w st) :
    Always w (simulateQ (keyImpl H held) (topRequestAnswer H.lanes D held.public st request))
      fun r => KeptSettled H stD.dealer.seeds w r.2 := by
  have build := fun b => always_signBottomOnce_keptSettled H D held stD st b top hkeys hseeds hparam
    heldTop settledTop kept
  cases request with
  | round1 i J b =>
    simp only [topRequestAnswer]
    split_ifs
    · rw [simulateQ_pure]
      exact Always.pure' kept
    · simp only [simulateQ_bind]
      refine Always.bind (build _) fun r hr => ?_
      rcases r with ⟨_ | ⟨tree, ρ⟩, st'⟩
      · simp only [simulateQ_pure]
        exact Always.pure' hr
      · simp only [simulateQ_bind, simulateQ_pure]
        exact Always.bind (Always.true _ _) fun _ _ => Always.pure' hr
  | round2 i J b parts =>
    simp only [topRequestAnswer]
    split_ifs
    · rw [simulateQ_pure]
      exact Always.pure' kept
    · rcases held.public.publicParam i with _ | publicParam
      · simp only [simulateQ_pure]
        exact Always.pure' kept
      · simp only [heldTop, simulateQ_bind]
        refine Always.bind (build _) fun r hr => ?_
        rcases r with ⟨_ | ⟨tree, ρ⟩, st'⟩
        · simp only [simulateQ_pure]
          exact Always.pure' hr
        · simp only [simulateQ_bind, simulateQ_pure]
          exact Always.bind (Always.true _ _) fun _ _ => Always.pure' hr

/-- A tree request on dealer keys has the law of the dealer's answer before and after the first
build when the held trees and kept opened values are settled. -/
private theorem treeAnswer_lawEq_of_keptSettled (aes : Aes) (D : Coalition C) (held : Held C)
    (stD : Tsig.SignerState C) (st : SignState C) (b : Fin (2 ^ LAYER_HEIGHT)) (top gen : GenTree)
    (hkeys : ∀ i, i ∉ D.1 → held.keys i = some (stD.dealer.keys i))
    (hseeds : gameSeeds D held.keys = stD.dealer.seeds)
    (hparam : heldParam D held.public = some stD.dealer.publicParam)
    (heldTop : heldTree D held.public .top = some top)
    (heldBottom : heldTree D held.public (.bottom b) = some gen) (htop : top.toTop = stD.dealer.top) :
    LawEq (fun w =>
        (Settled w (dealerTree (hiddenHash (romHash C aes) D).toHash stD.dealer.publicParam
          stD.dealer.seeds .top) top ∧
        Settled w (dealerTree (hiddenHash (romHash C aes) D).toHash stD.dealer.publicParam
          stD.dealer.seeds (.bottom b)) gen) ∧
        KeptSettled (hiddenHash (romHash C aes) D).toHash stD.dealer.seeds w st)
      ((fun r => (r.1, dealerStateOf stD r.2)) <$>
        simulateQ (keyImpl (hiddenHash (romHash C aes) D).toHash held)
          (signRequestAnswer (hiddenHash (romHash C aes) D).toHash.lanes D held.public st (.tree b)))
      (Tsig.answer (hiddenHash (romHash C aes) D).toHash (dealerStateOf stD st) (.tree b)) := by
  rcases h : st.trees b with _ | tree
  · exact lawEq_of_imp (treeAnswer_lawEq aes D held stD st b top gen hkeys hseeds hparam heldTop
      heldBottom htop h) fun _ hw => hw.1
  · exact lawEq_of_imp (treeAnswer_lawEq_of_cached aes D held stD st b tree h)
      fun _ hw t ρ ht => hw.2 b t ρ (by rw [h, ht])

/-- A computation with no coin reads only cached values after it runs, with the same result. -/
theorem replays_of_noCoin {α : Type} {oa : OracleComp (unifSpec + StreamWorld hs C) α}
    (h : AllQueriesSatisfy oa (IsNoCoin hs C)) :
    ∀ (w : World hs C) (z : α × World hs C), z ∈ support ((simulateQ worldImpl oa).run w) →
      Settled z.2 oa z.1 := by
  induction oa using OracleComp.inductionOn with
  | pure b =>
    intro w z hz
    rw [simulateQ_pure, StateT.run_pure] at hz
    simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact Settled.of_pure _ _
  | query_bind t k ih =>
    intro w z hz
    rw [allQueriesSatisfy_query_bind_iff] at h
    have split : ∀ w' : World hs C,
        (simulateQ worldImpl (liftM (OracleSpec.query t) >>= k)).run w' =
          (worldImpl t).run w' >>= fun p => (simulateQ worldImpl (k p.1)).run p.2 :=
      fun _ => by simp
    rw [split] at hz
    simp only [support_bind, Set.mem_iUnion] at hz
    obtain ⟨p, hp, hz⟩ := hz
    have hset := ih p.1 (h.2 p.1) p.2 z hz
    show (simulateQ worldImpl (liftM (OracleSpec.query t) >>= k)).run z.2 = pure (z.1, z.2)
    rw [split, worldImpl_cached h.1 hp z.2 (run_support_le _ _ _ hz), pure_bind]
    exact hset

section Natural

variable {m n : Type → Type} [Monad m] [Monad n] {F : ∀ {α}, m α → n α}

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
private theorem map_climb (hF : Cslib.IsMonadHom m n F) {α : Type}
    (hash : Merkle.Position → α → α → m α) :
    ∀ p c siblings, F (Merkle.climb hash p c siblings) =
      Merkle.climb (fun p l r => F (hash p l r)) p c siblings
  | _, c, [] => by simp only [Merkle.climb, hF.map_pure]
  | p, c, s :: rest => by
    simp only [Merkle.climb, hF.map_bind]
    congr 1
    funext parent
    exact map_climb hF hash _ _ rest

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
private theorem map_otsLeaf (hF : Cslib.IsMonadHom m n F) (lanes : Array UInt64 → m Lanes4)
    (publicParam : PublicParam) (layer : Layer) (e : UInt32) (msg : Array UInt64)
    (randomizer : Randomizer) (chainValues : Vector Digest V) :
    F (otsLeaf lanes publicParam layer e msg randomizer chainValues) =
      otsLeaf (fun x => F (lanes x)) publicParam layer e msg randomizer chainValues := by
  simp only [otsLeaf, messageDigest, hF.map_bind, map_th hF]
  refine bind_congr (m := n) fun d => ?_
  rcases codeword? d with _ | x
  · simp only [hF.map_pure]
  · simp only [hF.map_bind, hF.map_pure, map_ofFnInOrder hF, Xmss.chain, map_wotsChain hF,
      otsLeafHash, chainStep, map_th hF]
    rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Computing the layer root commutes with a monad map applied to the lane hash. -/
theorem map_layerRoot (hF : Cslib.IsMonadHom m n F) (lanes : Array UInt64 → m Lanes4)
    (publicParam : PublicParam) (layer : Layer) (e : ℕ) (msg : Array UInt64)
    (signature : LayerSignature) :
    F (layerRoot lanes publicParam layer e msg signature) =
      layerRoot (fun x => F (lanes x)) publicParam layer e msg signature := by
  simp only [layerRoot, hF.map_bind, map_otsLeaf hF]
  refine bind_congr (m := n) fun leaf => ?_
  rcases leaf with _ | leaf
  · simp only [hF.map_pure]
  · simp only [fold, hF.map_bind, hF.map_pure, map_climb hF, nodeHash, map_th hF]
    rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Threshold PRF evaluation commutes with a monad map applied to its hash operations. -/
theorem map_thresholdPrf (hF : Cslib.IsMonadHom m n F) (hash : Tsig.Hash C m)
    (seeds : C.Term → Seed) (publicParam : PublicParam) (address : Address) (suffix : Array UInt64) :
    F (Tsig.thresholdPrf hash seeds publicParam address suffix) =
      Tsig.thresholdPrf (mapHash F hash) seeds publicParam address suffix := by
  cases address <;> simp only [Tsig.thresholdPrf, hF.map_bind, hF.map_pure, map_F hF]
  rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
private theorem map_bottomTreeAfter (hF : Cslib.IsMonadHom m n F) (hash : Tsig.Hash C m)
    (publicParam : PublicParam) (seeds : C.Term → Seed) (top : Tsig.TopTree)
    (b : Fin (2 ^ LAYER_HEIGHT)) (gen : GenTree) :
    F (bottomTreeAfter hash publicParam seeds top b gen) =
      bottomTreeAfter (mapHash F hash) publicParam seeds top b gen := by
  simp only [bottomTreeAfter, hF.map_bind, map_otsSign hF, map_thresholdPrf hF]
  congr 1
  funext signature
  rcases signature with _ | ⟨randomizer, chainValues⟩
  · simp only [hF.map_pure]
  · simp only [hF.map_bind, hF.map_pure, map_treePath hF, map_layerRoot hF, apply_ite F]
    rfl

end Natural

/-- A bottom tree of `KeyGen` under the hidden streams makes no coin call. -/
theorem noCoin_bottomTree (aes : Aes) (D : Coalition C) (publicParam : PublicParam)
    (seeds : C.Term → Seed) (top : Tsig.TopTree) (b : Fin (2 ^ LAYER_HEIGHT)) :
    AllQueriesSatisfy (Tsig.bottomTree (hiddenHash (romHash C aes) D).toHash publicParam seeds top b)
      (IsNoCoin HashSpec C) := by
  set hash := (hiddenHash (romHash C aes) D).toHash
  have hl : ∀ x, AllQueriesSatisfy (hash.lanes x) (IsNoCoin HashSpec C) := fun x =>
    noCoin_liftStreams ((romHash_hashOnly aes).1 x)
  have hp : ∀ seed x, AllQueriesSatisfy (hash.prf seed x) (IsNoCoin HashSpec C) :=
    noCoin_prf aes D
  rw [bottomTree_eq_bind_dealerTree]
  refine allQueriesSatisfy_bind (dealerTree_allQueries hash hl hp _ _ _) fun gen => ?_
  have e1 : mapHash (fun {_} oa => simulateQ (hashQueryImpl hash) oa) freeHash =
      (⟨hash.lanes, hash.prf, fun _ _ _ _ => pure ⟨0, 0⟩⟩ :
        Tsig.Hash C (OracleComp (unifSpec + StreamWorld HashSpec C))) := by
    simp only [mapHash, freeHash, simulateQ_pure]
    congr 1
  have e2 : bottomTreeAfter hash publicParam seeds top b gen =
      bottomTreeAfter (⟨hash.lanes, hash.prf, fun _ _ _ _ => pure ⟨0, 0⟩⟩ :
        Tsig.Hash C (OracleComp (unifSpec + StreamWorld HashSpec C))) publicParam seeds top b gen :=
    rfl
  rw [e2, ← e1, ← map_bottomTreeAfter (simulateQ_isMonadHom (hashQueryImpl hash))]
  refine AllQueriesSatisfy.simulateQ (allQueriesSatisfy_of_forall (P := fun _ => True)
    (fun _ => trivial) _) fun t _ => ?_
  cases t with
  | lanes x => exact hl x
  | prf seed x => exact hp seed x

/-- After running under the hidden streams, the result of `dealerTree` is settled. -/
theorem dealerTree_settled_of_run (aes : Aes) (D : Coalition C) (publicParam : PublicParam)
    (seeds : C.Term → Seed) (tree : Tree) (w : World HashSpec C) (z : GenTree × World HashSpec C)
    (hz : z ∈ support ((simulateQ worldImpl
      (dealerTree (hiddenHash (romHash C aes) D).toHash publicParam seeds tree)).run w)) :
    Settled z.2 (dealerTree (hiddenHash (romHash C aes) D).toHash publicParam seeds tree) z.1 := by
  have hl : ∀ x, AllQueriesSatisfy ((hiddenHash (romHash C aes) D).toHash.lanes x)
      (IsNoCoin HashSpec C) := fun x => noCoin_liftStreams ((romHash_hashOnly aes).1 x)
  exact replays_of_noCoin (dealerTree_allQueries _ hl (noCoin_prf aes D) publicParam seeds tree) w z hz

/-- **The settled trees of the dealer**. Each first build of a bottom tree in the state `stD`
is the settled value of `Tsig.bottomTree` in the world `w`. -/
def DealerTreesSettled (H : Tsig.Hash C (OracleComp (unifSpec + StreamWorld hs C)))
    (stD : Tsig.SignerState C) (w : World hs C) : Prop :=
  ∀ b tree, stD.trees b = some tree →
    Settled w (Tsig.bottomTree H stD.dealer.publicParam stD.dealer.seeds stD.dealer.top b) tree

/-- After each build `Tsig.bottomOnce` of the dealer under the hidden streams, its result is the
settled value of `Tsig.bottomTree`, and the settled trees stay settled. -/
private theorem bottomOnce_dealerTreesSettled (aes : Aes) (D : Coalition C) (stD : Tsig.SignerState C)
    (b : Fin (2 ^ LAYER_HEIGHT)) (w : World HashSpec C)
    (z : (Option Tsig.BottomTree × Tsig.SignerState C) × World HashSpec C)
    (hz : z ∈ support ((simulateQ worldImpl
      (Tsig.bottomOnce (hiddenHash (romHash C aes) D).toHash stD b)).run w))
    (settled : DealerTreesSettled (hiddenHash (romHash C aes) D).toHash stD w) :
    z.1.2.dealer = stD.dealer ∧
      DealerTreesSettled (hiddenHash (romHash C aes) D).toHash z.1.2 z.2 ∧
      Settled z.2 (Tsig.bottomTree (hiddenHash (romHash C aes) D).toHash stD.dealer.publicParam
        stD.dealer.seeds stD.dealer.top b) z.1.1 := by
  set H := (hiddenHash (romHash C aes) D).toHash
  unfold Tsig.bottomOnce at hz
  rcases cached : stD.trees b with _ | tree
  · rw [cached, simulateQ_bind, StateT.run_bind] at hz
    obtain ⟨p, hp, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    have hset := replays_of_noCoin (noCoin_bottomTree aes D _ _ _ b) w p hp
    have le : w ≤ p.2 := run_support_le _ _ _ hp
    refine ⟨rfl, fun b' tree' h => ?_, hset⟩
    by_cases hb : b' = b
    · subst hb
      simp only [Function.update_self, Option.some.injEq] at h
      rw [← h]
      exact hset
    · simp only [ne_eq, hb, not_false_eq_true, Function.update_of_ne] at h
      exact (settled b' tree' h).mono le
  · rw [cached, simulateQ_pure, StateT.run_pure] at hz
    simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨rfl, settled, settled b tree cached⟩

private theorem dealerTreesSettled_mono {H : Tsig.Hash C (OracleComp (unifSpec + StreamWorld hs C))}
    {stD : Tsig.SignerState C} {w w' : World hs C} (h : DealerTreesSettled H stD w) (le : w ≤ w') :
    DealerTreesSettled H stD w' :=
  fun b t ht => (h b t ht).mono le

/-- Each answer `Tsig.answer` of the dealer under the hidden streams keeps the values of the dealer
and the settled trees of the dealer. -/
theorem answer_dealerTreesSettled (aes : Aes) (D : Coalition C) (stD : Tsig.SignerState C)
    (request : Tsig.Request C) (w : World HashSpec C)
    (z : (Tsig.OperatorSpec C request × Tsig.SignerState C) × World HashSpec C)
    (hz : z ∈ support ((simulateQ worldImpl
      (Tsig.answer (hiddenHash (romHash C aes) D).toHash stD request)).run w))
    (settled : DealerTreesSettled (hiddenHash (romHash C aes) D).toHash stD w) :
    z.1.2.dealer = stD.dealer ∧ DealerTreesSettled (hiddenHash (romHash C aes) D).toHash z.1.2 z.2 := by
  set H := (hiddenHash (romHash C aes) D).toHash
  have keep : ∀ {β : Type} (s : Tsig.SignerState C) (w₀ : World HashSpec C)
      (k : OracleComp (unifSpec + StreamWorld HashSpec C) (β × Tsig.SignerState C))
      (y : (β × Tsig.SignerState C) × World HashSpec C),
      y ∈ support ((simulateQ worldImpl k).run w₀) → Always w₀ k (fun r => r.2 = s) →
      DealerTreesSettled H s w₀ → y.1.2 = s ∧ DealerTreesSettled H y.1.2 y.2 :=
    fun s w₀ k y hy hk h => by
      have e : y.1.2 = s := hk w₀ le_rfl y hy
      exact ⟨e, e ▸ dealerTreesSettled_mono h (run_support_le _ _ _ hy)⟩
  cases request with
  | corrupt i =>
    dsimp only [Tsig.answer] at hz
    split_ifs at hz
    · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨rfl, settled⟩
    · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨rfl, settled⟩
  | tree b =>
    dsimp only [Tsig.answer] at hz
    rw [simulateQ_bind, StateT.run_bind] at hz
    obtain ⟨p, hp, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
    obtain ⟨hdealer, hp₂, -⟩ := bottomOnce_dealerTreesSettled aes D stD b w p hp settled
    obtain ⟨⟨tree, s⟩, w₁⟩ := p
    refine (fun h => ⟨h.1 ▸ hdealer, h.2⟩) (keep s w₁ _ z hz ?_ hp₂)
    rcases tree with _ | tree
    · exact Always.pure' rfl
    · exact Always.bind (Always.true _ _) fun _ _ => Always.pure' rfl
  | round1 i J leafIndex message =>
    dsimp only [Tsig.answer] at hz
    split_ifs at hz
    · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨rfl, settled⟩
    · rw [simulateQ_bind, StateT.run_bind] at hz
      obtain ⟨p, hp, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨rfl, dealerTreesSettled_mono settled (run_support_le _ w p hp)⟩
  | round2 i J leafIndex message parts =>
    dsimp only [Tsig.answer] at hz
    split_ifs at hz
    · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨rfl, settled⟩
    · rw [simulateQ_bind, StateT.run_bind] at hz
      obtain ⟨p, hp, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
      obtain ⟨hdealer, hp₂, -⟩ := bottomOnce_dealerTreesSettled aes D stD _ w p hp settled
      obtain ⟨⟨tree, s⟩, w₁⟩ := p
      refine (fun h => ⟨h.1 ▸ hdealer, h.2⟩) (keep s w₁ _ z hz ?_ hp₂)
      rcases tree with _ | tree
      · exact Always.pure' rfl
      · exact Always.bind (Always.true _ _) fun _ _ =>
          Always.bind (Always.true _ _) fun _ _ => Always.pure' rfl

/-- The honest one-time signature and leaf path after the dealer obtains the bottom tree. -/
def honestRest (H : Tsig.Hash C (OracleComp (unifSpec + StreamWorld hs C))) (dealer : Tsig.Dealer C)
    (leafIndex : LeafIndex) (message : Message) :
    Option Tsig.BottomTree → OracleComp (unifSpec + StreamWorld hs C) (Option Signature)
  | none => pure none
  | some tree => do
      let some (randomizer, chainValues) ← otsSign H.lanes dealer.publicParam
          (Tsig.thresholdPrf H dealer.seeds) .bottom leafIndex message.toArray | return none
      let path ← Tsig.treePath H dealer.publicParam .bottom tree.ends leafIndex.toNat
      return some ⟨leafIndex, ⟨randomizer, chainValues, path⟩, tree.topSignature⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The honest signature of the dealer is its bottom tree, then `honestRest`. -/
private theorem honestSignature_eq_bind (H : Tsig.Hash C (OracleComp (unifSpec + StreamWorld hs C)))
    (dealer : Tsig.Dealer C) (leafIndex : LeafIndex) (message : Message) :
    Tsig.honestSignature H dealer leafIndex message =
      Tsig.bottomTree H dealer.publicParam dealer.seeds dealer.top (Tsig.treeOf leafIndex) >>=
        honestRest H dealer leafIndex message := by
  unfold Tsig.honestSignature
  refine bind_congr fun t => ?_
  rcases t with _ | t <;> rfl

/-- If the bottom tree for the leaf index is settled, the honest signature has the law of its
continuation on that tree. -/
private theorem honestSignature_lawEq_of_settled (H : Tsig.Hash C (OracleComp (unifSpec + StreamWorld hs C)))
    (dealer : Tsig.Dealer C) (leafIndex : LeafIndex) (message : Message)
    (tree : Option Tsig.BottomTree) :
    LawEq (fun w => Settled w (Tsig.bottomTree H dealer.publicParam dealer.seeds dealer.top
        (Tsig.treeOf leafIndex)) tree)
      (Tsig.honestSignature H dealer leafIndex message) (honestRest H dealer leafIndex message tree) := by
  rw [honestSignature_eq_bind]
  exact LawEq.bind_settled (fun _ hw => hw) _

/-- The honest signature of the dealer after its build `Tsig.bottomOnce` of the bottom tree of the
leaf index has the law of the honest signature, in each world with the settled trees of the
dealer. -/
theorem bottomOnce_honestRest_lawEq (H : Tsig.Hash C (OracleComp (unifSpec + StreamWorld hs C)))
    (stD : Tsig.SignerState C) (leafIndex : LeafIndex) (message : Message) :
    LawEq (DealerTreesSettled H stD)
      (Tsig.bottomOnce H stD (Tsig.treeOf leafIndex) >>= fun r =>
        honestRest H stD.dealer leafIndex message r.1)
      (Tsig.honestSignature H stD.dealer leafIndex message) := by
  unfold Tsig.bottomOnce
  rcases cached : stD.trees (Tsig.treeOf leafIndex) with _ | tree
  · refine LawEq.of_eq ?_
    simp only [bind_assoc, pure_bind, honestSignature_eq_bind]
  · simp only [pure_bind]
    exact lawEq_symm (lawEq_of_imp (honestSignature_lawEq_of_settled H stD.dealer leafIndex message
      tree) fun _ hw => hw _ tree cached)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- On the held dealer keys, once verification succeeds and enough operators are released, the
test compares the forgery with the honest signature computed from the bottom tree. -/
theorem simulateQ_signTest_eq_honestRest (H : Tsig.Hash C (OracleComp (unifSpec + StreamWorld hs C)))
    (D : Coalition C) (held : Held C) (stD : Tsig.SignerState C) (st : SignState C)
    (forgery : Tsig.Forgery) (top : GenTree)
    (hkeys : ∀ i, i ∉ D.1 → held.keys i = some (stD.dealer.keys i))
    (hseeds : gameSeeds D held.keys = stD.dealer.seeds)
    (hparam : heldParam D held.public = some stD.dealer.publicParam)
    (heldTop : heldTree D held.public .top = some top) :
    simulateQ (keyImpl H held) (signTest H.lanes D held.public st forgery) = (do
      let verified ← verifyWith H.lanes ⟨top.root, stD.dealer.publicParam⟩ forgery.message
        forgery.signature
      if (releasedAt D st forgery.signature.leafIndex forgery.message).card < C.t then pure verified
      else (fun honest => verified && decide (honest ≠ some forgery.signature)) <$>
        (signBottomAt H held D stD st (Tsig.treeOf forgery.signature.leafIndex) >>= fun r =>
          honestRest H stD.dealer forgery.signature.leafIndex forgery.message r.1)) := by
  have holders : ∀ T, (honestHolder D held.public T).isSome :=
    honestHolder_isSome D held.public fun i hi => by simp [Held.public, hkeys i hi]
  rw [simulateQ_signTest H held D holders st forgery stD.dealer.publicParam top hparam heldTop, hseeds]
  refine bind_congr fun verified => ?_
  dsimp only
  split_ifs
  · rfl
  unfold signBottomAt
  simp only [map_bind, bind_map_left]
  refine bind_congr fun r => ?_
  obtain ⟨tree, st'⟩ := r
  rcases tree with _ | ⟨tree, ρ⟩
  · simp [honestRest]
  · simp only [Option.map_some, honestRest, map_bind]
    refine bind_congr fun ots => ?_
    rcases ots with _ | ⟨randomizer, chainValues⟩
    · simp
    · simp

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
private theorem corrupt_mapM_run (H : Tsig.Hash C (OracleComp (unifSpec + hs))) (D : Coalition C)
    (leafIndex : LeafIndex) (message : Message) :
    ∀ (l : List C.Party) (st : Tsig.SignerState C), st.corrupt ⊆ D.1 →
      ∀ z ∈ support (((l.mapM fun i => if i ∈ D.1 then
          Tsig.operatorOracle (Tsig.scheme C H) (.corrupt i) else
          (pure none : GameM hs C (Option (Tsig.Keys C)))).run st).run),
        z.1.2.corrupt = st.corrupt ∪ (l.filter (· ∈ D.1)).toFinset ∧
          Tsig.signersAt z.2 leafIndex message = (l.filter (· ∈ D.1)).toFinset
  | [], st, _, z, hz => by
    simp only [List.mapM_nil, StateT.run_pure, WriterT.run_pure', support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    simp [Tsig.signersAt]
  | i :: l, st, hsub, z, hz => by
    rw [List.mapM_cons, StateT.run_bind, WriterT.run_bind'] at hz
    obtain ⟨p, hp, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
    obtain ⟨hpst, hplog⟩ : p.1.2.corrupt = (if i ∈ D.1 then insert i st.corrupt else st.corrupt) ∧
        Tsig.signersAt p.2 leafIndex message = (if i ∈ D.1 then {i} else ∅) := by
      by_cases hi : i ∈ D.1
      · have hcard : ¬ C.t - 1 < (insert i st.corrupt).card :=
          not_lt.2 ((Finset.card_le_card (Finset.insert_subset hi hsub)).trans D.2)
        simp only [hi, ↓reduceIte, Tsig.operatorOracle, Tsig.scheme, StateT.run, WriterT.run,
          StateT.mk, WriterT.mk, Tsig.answer, hcard, map_pure] at hp
        subst hp
        simp [hi, Tsig.signersAt, Tsig.signerOf]
      · simp only [hi, ↓reduceIte, StateT.run_pure, WriterT.run_pure', support_pure,
          Set.mem_singleton_iff] at hp
        subst hp
        simp [hi, Tsig.signersAt]
    have hsub' : p.1.2.corrupt ⊆ D.1 := by
      rw [hpst]
      split_ifs with hi
      · exact Finset.insert_subset hi hsub
      · exact hsub
    simp only [support_map, Set.mem_image] at hz
    obtain ⟨q, hq, rfl⟩ := hz
    rw [StateT.run_bind, WriterT.run_bind'] at hq
    obtain ⟨r, hr, hq⟩ := (mem_support_bind_iff _ _ _).1 hq
    obtain ⟨hrst, hrlog⟩ := corrupt_mapM_run H D leafIndex message l p.1.2 hsub' r hr
    simp only [StateT.run_pure, WriterT.run_pure', map_pure, support_pure,
      Set.mem_singleton_iff] at hq
    subst hq
    refine ⟨?_, ?_⟩
    · simp only [Prod.map, id] at hrst ⊢
      rw [hrst, hpst]
      by_cases hi : i ∈ D.1 <;> simp [hi, Finset.insert_union, Finset.union_insert]
    · simp only [Prod.map, id]
      simp only [Tsig.signersAt, List.filterMap_append, List.toFinset_append] at hplog hrlog ⊢
      rw [hplog, hrlog]
      by_cases hi : i ∈ D.1 <;> simp [hi]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- After `corruptCoalition`, from a state with no corruption, the released operators of the
log at each leaf index and message are the coalition. -/
theorem signersAt_corruptCoalition (H : Tsig.Hash C (OracleComp (unifSpec + hs))) (D : Coalition C)
    (st : Tsig.SignerState C) (hst : st.corrupt = ∅) (leafIndex : LeafIndex) (message : Message) :
    ∀ z ∈ support (((corruptCoalition H D).run st).run),
      z.1.2.corrupt = D.1 ∧ Tsig.signersAt z.2 leafIndex message = D.1 := by
  intro z hz
  unfold corruptCoalition at hz
  rw [StateT.run_bind, WriterT.run_bind'] at hz
  obtain ⟨p, hp, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
  obtain ⟨hpst, hplog⟩ := corrupt_mapM_run H D leafIndex message C.parties st
    (by rw [hst]; exact Finset.empty_subset _) p hp
  simp only [StateT.run_pure, WriterT.run_pure', map_pure, support_pure,
    Set.mem_singleton_iff] at hz
  subst hz
  have hfilter : (C.parties.filter (· ∈ D.1)).toFinset = D.1 := by
    ext i
    simp [Committee.parties]
  simp only [Prod.map, id, List.empty_eq, List.append_nil]
  exact ⟨by rw [hpst, hst, hfilter, Finset.empty_union], by rw [hplog, hfilter]⟩

/-- The bottom tree that a request of the forgery claim can build. -/
def requestTree : Tsig.Request C → Fin (2 ^ LAYER_HEIGHT)
  | .corrupt _ => 0
  | .tree b => b
  | .round1 _ _ leafIndex _ => Tsig.treeOf leafIndex
  | .round2 _ _ leafIndex _ _ => Tsig.treeOf leafIndex

/-- For a request other than corruption, signing on the dealer's held keys gives the law of the
dealer's answer under the state map when the relevant trees and opened values are settled. -/
theorem signRequestAnswer_lawEq (aes : Aes) (D : Coalition C) (held : Held C)
    (stD : Tsig.SignerState C) (st : SignState C) (request : Tsig.Request C)
    (notCorrupt : ∀ i, request ≠ .corrupt i) (top gen : GenTree)
    (hkeys : ∀ i, i ∉ D.1 → held.keys i = some (stD.dealer.keys i)) (corrupt : stD.corrupt = D.1)
    (hseeds : gameSeeds D held.keys = stD.dealer.seeds)
    (hparam : heldParam D held.public = some stD.dealer.publicParam)
    (heldTop : heldTree D held.public .top = some top)
    (heldBottom : heldTree D held.public (.bottom (requestTree request)) = some gen)
    (htop : top.toTop = stD.dealer.top) :
    LawEq (fun w =>
        (Settled w (dealerTree (hiddenHash (romHash C aes) D).toHash stD.dealer.publicParam
          stD.dealer.seeds .top) top ∧
        Settled w (dealerTree (hiddenHash (romHash C aes) D).toHash stD.dealer.publicParam
          stD.dealer.seeds (.bottom (requestTree request))) gen) ∧
        KeptSettled (hiddenHash (romHash C aes) D).toHash stD.dealer.seeds w st)
      ((fun r => (r.1, dealerStateOf stD r.2)) <$>
        simulateQ (keyImpl (hiddenHash (romHash C aes) D).toHash held)
          (signRequestAnswer (hiddenHash (romHash C aes) D).toHash.lanes D held.public st request))
      (Tsig.answer (hiddenHash (romHash C aes) D).toHash (dealerStateOf stD st) request) := by
  cases request with
  | corrupt i => exact absurd rfl (notCorrupt i)
  | tree b =>
    exact treeAnswer_lawEq_of_keptSettled aes D held stD st b top gen hkeys hseeds hparam heldTop
      heldBottom htop
  | round1 i J leafIndex message =>
    exact LawEq.of_eq (signRequestAnswer_round1_eq_answer _ held D stD hkeys corrupt st i J
      leafIndex message)
  | round2 i J leafIndex message parts =>
    exact lawEq_of_imp (signRequestAnswer_round2_lawEq aes D held stD st i J leafIndex message parts
      top gen hkeys corrupt hseeds hparam heldTop heldBottom htop) fun _ hw => hw.1

/-- **The related logs**. At each leaf index and message, the released operators of `signAux`
in the state `st` are the released operators of the log of the game of the dealer. -/
def LogRelated (D : Coalition C) (st : SignState C) (log : QueryLog (Tsig.OperatorSpec C)) : Prop :=
  ∀ leafIndex message, releasedAt D st leafIndex message = Tsig.signersAt log leafIndex message

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- After `corruptCoalition` from a state with no corruption, the logs of `SignState.init` and of
the game are related. -/
theorem logRelated_corruptCoalition (H : Tsig.Hash C (OracleComp (unifSpec + hs))) (D : Coalition C)
    (st : Tsig.SignerState C) (hst : st.corrupt = ∅) :
    ∀ z ∈ support (((corruptCoalition H D).run st).run), LogRelated D SignState.init z.2 :=
  fun z hz leafIndex message => by
    rw [(signersAt_corruptCoalition H D st hst leafIndex message z hz).2]
    simp [releasedAt, SignState.init, Tsig.signersAt]

/-- One logged entry on both sides keeps the logs related. -/
theorem logRelated_append (D : Coalition C) (st st' : SignState C)
    (log : QueryLog (Tsig.OperatorSpec C)) (entry : (request : Tsig.Request C) × Tsig.OperatorSpec C request)
    (related : LogRelated D st log) :
    LogRelated D { st' with log := st.log ++ [entry] } (log ++ [entry]) := fun leafIndex message => by
  have h := related leafIndex message
  simp only [releasedAt, Tsig.signersAt, List.filterMap_append, List.toFinset_append] at h ⊢
  rw [← h, Finset.union_assoc]

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing
