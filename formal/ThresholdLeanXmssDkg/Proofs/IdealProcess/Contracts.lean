module

public import ThresholdLeanXmssDkg.Proofs.IdealProcess.DealerComparison

/-!
# Signing requests on held dealer keys

The requests use the dealer's signing operations with the bottom-tree build supplied by the held
keys. A cached tree requires no further hash call.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec

variable {ι : Type} {hs : OracleSpec ι} {C : Committee}

section Natural

variable {m n : Type → Type} [Monad m] [Monad n] {F : ∀ {α}, m α → n α}

/-- A monad map commutes with the top codeword search on the mapped hash. -/
theorem map_topCodeword (hF : Cslib.IsMonadHom m n F) (hash : Tsig.Hash C m)
    (publicParam : PublicParam) (e : UInt32) (root ρ : Digest) :
    F (topCodeword hash publicParam e root ρ) =
      topCodeword (mapHash F hash) publicParam e root ρ := by
  simp only [topCodeword, hF.map_bind, map_findCodeword hF]
  rfl

/-- A monad map commutes with partial evaluation, codeword search and hashing in the second top
signing round. -/
theorem map_topSignRound2 (hF : Cslib.IsMonadHom m n F) (hash : Tsig.Hash C m)
    (evalPart : Tsig.Point → m Digest)
    (search : Digest → m (Option (Randomizer × Vector (Fin CHAIN_LENGTH) V)))
    (publicParam : PublicParam) (J : C.Quorum) (i : C.Party) (top : GenTree)
    (b : Fin (2 ^ LAYER_HEIGHT)) (parts : C.Party → Digest) :
    F (topSignRound2 hash evalPart search publicParam J i top b parts) =
      topSignRound2 (mapHash F hash) (fun x => F (evalPart x)) (fun ρ => F (search ρ)) publicParam
        J i top b parts := by
  unfold topSignRound2
  simp only [hF.map_bind, map_commitmentAt hF]
  congr 1
  funext own
  congr 1
  funext c
  split_ifs
  · simp only [hF.map_pure]
  · simp only [hF.map_bind]
    congr 1
    funext found
    rcases found with _ | ⟨_, x⟩
    · simp only [hF.map_pure]
    · simp only [hF.map_bind, hF.map_pure, map_ofFnInOrder hF, apply_ite F, hF.map_map]

end Natural

/-- The randomizer search of the top layer reads only the lane calls of the hash calls. -/
private theorem topCodeword_of_lanes {m : Type → Type} [Monad m] (hash other : Tsig.Hash C m)
    (lanes : hash.lanes = other.lanes) :
    topCodeword hash = topCodeword other := by
  obtain ⟨_, _, _⟩ := hash
  obtain ⟨_, _, _⟩ := other
  subst lanes
  rfl

/-- Round 2 of the top layer reads only the lane calls of the hash calls. -/
private theorem topSignRound2_of_lanes {m : Type → Type} [Monad m] (hash other : Tsig.Hash C m)
    (lanes : hash.lanes = other.lanes) :
    topSignRound2 hash = topSignRound2 other := by
  obtain ⟨_, _, _⟩ := hash
  obtain ⟨_, _, _⟩ := other
  subst lanes
  rfl

namespace Signing

/-- Round 1 of a top request of `signAux` on the held keys of an operator is round 1 of
`topAnswerWith` on its keys, with the first build of bottom tree `b` of `signAux` in the place of
`Tsig.bottomOnce`. -/
private theorem simulateQ_topRequestAnswer_round1 (hash : Tsig.Hash C (OracleComp (unifSpec + hs)))
    (held : Held C) (D : Coalition C) (st : SignState C) (i : C.Party) (J : C.Quorum)
    (b : Fin (2 ^ LAYER_HEIGHT)) (keys : Tsig.Keys C) (hkeys : held.keys i = some keys) :
    simulateQ (keyImpl hash held) (topRequestAnswer hash.lanes D held.public st (.round1 i J b)) =
      (if i ∈ D.1 ∨ i ∉ J.1 then pure (none, st) else do
        let (tree, st) ← simulateQ (keyImpl hash held)
          (signBottomOnce hash.lanes D held.public st b)
        match tree with
        | none => pure (none, st)
        | some (tree, _) => do
            let part ← Tsig.eval hash keys i J (.randomizer .top (topKey b)) (rootMessage tree.root)
            pure (some part, st)) := by
  have hpublic : (held.public.publicParam i).isNone = false := by
    simp [Held.public, hkeys]
  simp only [topRequestAnswer, hpublic, Bool.false_eq_true, or_false]
  split_ifs
  · rfl
  · simp only [simulateQ_bind]
    congr 1
    funext found
    obtain ⟨tree, st'⟩ := found
    rcases tree with _ | ⟨tree, ρ⟩
    · rfl
    · simp only [simulateQ_bind, simulateQ_pure, simulateQ_keyedEval hash held i keys hkeys]
      rfl

/-- The second top-request round on held keys uses the dealer's partial evaluation and codeword
search with the bottom-tree build from `signAux`. -/
private theorem simulateQ_topRequestAnswer_round2 (hash : Tsig.Hash C (OracleComp (unifSpec + hs)))
    (held : Held C) (D : Coalition C) (st : SignState C) (i : C.Party) (J : C.Quorum)
    (b : Fin (2 ^ LAYER_HEIGHT)) (parts : C.Party → Digest) (keys : Tsig.Keys C)
    (hkeys : held.keys i = some keys) (top : GenTree)
    (heldTop : heldTree D held.public .top = some top) :
    simulateQ (keyImpl hash held)
        (topRequestAnswer hash.lanes D held.public st (.round2 i J b parts)) =
      (if i ∈ D.1 ∨ i ∉ J.1 then pure (none, st) else do
        let (tree, st) ← simulateQ (keyImpl hash held)
          (signBottomOnce hash.lanes D held.public st b)
        match tree with
        | none => pure (none, st)
        | some (tree, _) => do
            let values ← topSignRound2 hash
              (fun x => Tsig.eval hash keys i J x (rootMessage tree.root))
              (topCodeword hash keys.publicParam (topKey b) tree.root) keys.publicParam J i top b
              parts
            pure (values, st)) := by
  have hF := simulateQ_isMonadHom (keyImpl hash held)
  have hlanes : (mapHash (simulateQ (keyImpl hash held)) (publicStepHash (C := C) hash.lanes)).lanes =
      hash.lanes := funext fun x => simulateQ_keyImpl_lift hash held _
  have hpublic : held.public.publicParam i = some keys.publicParam := by
    simp [Held.public, hkeys]
  simp only [topRequestAnswer, hpublic, heldTop]
  split_ifs
  · rfl
  · simp only [simulateQ_bind]
    congr 1
    funext found
    obtain ⟨tree, st'⟩ := found
    rcases tree with _ | ⟨tree, ρ⟩
    · rfl
    · simp only [simulateQ_bind, simulateQ_pure, map_topSignRound2 hF, map_topCodeword hF,
        topSignRound2_of_lanes _ hash hlanes, topCodeword_of_lanes _ hash hlanes,
        simulateQ_keyedEval hash held i keys hkeys]
      rfl

/-- The state of the operators of the dealer `stD` with the locks and the first builds of the
bottom trees of the state `st` of `signAux`. -/
def dealerStateOf (stD : Tsig.SignerState C) (st : SignState C) : Tsig.SignerState C :=
  { stD with bound := st.bound, trees := fun b => (st.trees b).map (Option.map Prod.fst) }

/-- The first build of bottom tree `b` of `signAux` on the held keys, with its state as a state of
the operators of the dealer `stD`. -/
def signBottomAt (hash : Tsig.Hash C (OracleComp (unifSpec + hs))) (held : Held C)
    (D : Coalition C) (stD : Tsig.SignerState C) (st : SignState C) (b : Fin (2 ^ LAYER_HEIGHT)) :
    OracleComp (unifSpec + hs) (Option Tsig.BottomTree × Tsig.SignerState C) :=
  (fun r => (r.1.map Prod.fst, dealerStateOf stD r.2)) <$>
    simulateQ (keyImpl hash held) (signBottomOnce hash.lanes D held.public st b)

/-- The bottom tree of a top request. -/
def topRequestTree : TopRequest C → Fin (2 ^ LAYER_HEIGHT)
  | .round1 _ _ b => b
  | .round2 _ _ b _ => b

/-- `topAnswer` of the dealer on the state `st` with the build `built` of the bottom tree of the
request in the place of `Tsig.bottomOnce`. -/
def topAnswerAfter (hash : Tsig.Hash C (OracleComp (unifSpec + hs))) (D : Coalition C)
    (top : GenTree) (st : Tsig.SignerState C) (request : TopRequest C)
    (built : OracleComp (unifSpec + hs) (Option Tsig.BottomTree × Tsig.SignerState C)) :
    OracleComp (unifSpec + hs) (TopSessionSpec C request × Tsig.SignerState C) :=
  match request with
  | .round1 i J b =>
      if i ∈ D.1 ∨ i ∉ J.1 then pure (none, st) else do
        let (tree, st) ← built
        match tree with
        | none => pure (none, st)
        | some tree => do
            let part ← realTopPart hash st i J b tree (.randomizer .top (topKey b))
            pure (some part, st)
  | .round2 i J b parts =>
      if i ∈ D.1 ∨ i ∉ J.1 then pure (none, st) else do
        let (tree, st) ← built
        match tree with
        | none => pure (none, st)
        | some tree => do
            let values ← topSignRound2 hash (realTopPart hash st i J b tree)
              (realTopSearch hash st b tree) st.dealer.publicParam J i top b parts
            pure (values, st)

/-- The top answer uses `Tsig.bottomOnce` for the tree selected by the request. -/
theorem topAnswer_eq_topAnswerAfter (hash : Tsig.Hash C (OracleComp (unifSpec + hs)))
    (D : Coalition C) (top : GenTree) (st : Tsig.SignerState C) (request : TopRequest C) :
    topAnswer hash D top st request =
      topAnswerAfter hash D top st request (Tsig.bottomOnce hash st (topRequestTree request)) := by
  cases request <;> rfl

/-- On held dealer keys a top request uses the dealer's answer on the held top tree, with the
bottom-tree build supplied by `signAux`. -/
theorem topRequestAnswer_eq_topAnswerAfter (hash : Tsig.Hash C (OracleComp (unifSpec + hs)))
    (held : Held C) (D : Coalition C) (stD : Tsig.SignerState C) (top : GenTree)
    (hkeys : ∀ i, i ∉ D.1 → held.keys i = some (stD.dealer.keys i))
    (heldTop : heldTree D held.public .top = some top) (st : SignState C) (request : TopRequest C) :
    (fun r => (r.1, dealerStateOf stD r.2)) <$>
        simulateQ (keyImpl hash held) (topRequestAnswer hash.lanes D held.public st request) =
      topAnswerAfter hash D top (dealerStateOf stD st) request
        (signBottomAt hash held D stD st (topRequestTree request)) := by
  cases request with
  | round1 i J b =>
    by_cases hc : i ∈ D.1 ∨ i ∉ J.1
    · rcases hc with h | h <;> simp [topRequestAnswer, topAnswerAfter, h]
    · have hi : i ∉ D.1 := fun h => hc (Or.inl h)
      rw [simulateQ_topRequestAnswer_round1 hash held D st i J b _ (hkeys i hi)]
      simp only [topAnswerAfter, topRequestTree, signBottomAt, hc, ite_false, bind_map_left]
      refine (map_bind _ _ _).trans ?_
      congr 1
      funext found
      obtain ⟨tree, st'⟩ := found
      rcases tree with _ | ⟨tree, ρ⟩
      · exact map_pure _ _
      · refine (map_bind _ _ _).trans ?_
        rfl
  | round2 i J b parts =>
    by_cases hc : i ∈ D.1 ∨ i ∉ J.1
    · rcases hc with h | h <;> simp [topRequestAnswer, topAnswerAfter, h]
    · have hi : i ∉ D.1 := fun h => hc (Or.inl h)
      rw [simulateQ_topRequestAnswer_round2 hash held D st i J b parts _ (hkeys i hi) top heldTop]
      simp only [topAnswerAfter, topRequestTree, signBottomAt, hc, ite_false, bind_map_left]
      refine (map_bind _ _ _).trans ?_
      congr 1
      funext found
      obtain ⟨tree, st'⟩ := found
      rcases tree with _ | ⟨tree, ρ⟩
      · exact map_pure _ _
      · dsimp only [realTopPart, realTopSearch, dealerStateOf]
        refine (map_bind _ _ _).trans ?_
        rfl

/-- On held dealer keys the first signing round agrees with the dealer's answer with the
coalition marked corrupt. -/
theorem signRequestAnswer_round1_eq_answer (hash : Tsig.Hash C (OracleComp (unifSpec + hs)))
    (held : Held C) (D : Coalition C) (stD : Tsig.SignerState C)
    (hkeys : ∀ i, i ∉ D.1 → held.keys i = some (stD.dealer.keys i)) (corrupt : stD.corrupt = D.1)
    (st : SignState C) (i : C.Party) (J : C.Quorum) (leafIndex : LeafIndex) (message : Message) :
    (fun r => (r.1, dealerStateOf stD r.2)) <$>
        simulateQ (keyImpl hash held)
          (signRequestAnswer hash.lanes D held.public st (.round1 i J leafIndex message)) =
      Tsig.answer hash (dealerStateOf stD st) (.round1 i J leafIndex message) := by
  by_cases hi : i ∈ D.1
  · simp only [signRequestAnswer, Tsig.answer, hi, true_or, ite_true, simulateQ_pure, dealerStateOf,
      corrupt]
    exact map_pure _ _
  · rw [simulateQ_signRequestAnswer_round1 hash held D st i J leafIndex message _ (hkeys i hi)]
    simp only [Tsig.answer, dealerStateOf, corrupt]
    split_ifs
    · exact map_pure _ _
    · refine (map_bind _ _ _).trans ?_
      rfl

/-- Round 2 of `Tsig.answer` of the dealer on the state `st` with the build `built` of the bottom
tree in the place of `Tsig.bottomOnce`. -/
def answerRound2After (hash : Tsig.Hash C (OracleComp (unifSpec + hs))) (st : Tsig.SignerState C)
    (i : C.Party) (J : C.Quorum) (leafIndex : LeafIndex) (message : Message)
    (parts : C.Party → Digest)
    (built : OracleComp (unifSpec + hs) (Option Tsig.BottomTree × Tsig.SignerState C)) :
    OracleComp (unifSpec + hs) (Option (Vector (Option Digest) V) × Tsig.SignerState C) :=
  if i ∈ st.corrupt ∨ i ∉ J.1 ∨ st.bound leafIndex ≠ some message then pure (none, st) else do
    let (tree, st) ← built
    match tree with
    | none => pure (none, st)
    | some tree => do
        let own ← Tsig.eval hash (st.dealer.keys i) i J (.randomizer .bottom leafIndex) message
        let values ← Tsig.signRound2 hash (st.dealer.keys i) i J tree.commitments[Tsig.keyOf leafIndex]
          leafIndex message (Function.update parts i own)
        pure (values, st)

/-- The second-round answer uses `Tsig.bottomOnce` for the tree containing the requested leaf. -/
theorem answer_round2_eq_answerRound2After (hash : Tsig.Hash C (OracleComp (unifSpec + hs)))
    (st : Tsig.SignerState C) (i : C.Party) (J : C.Quorum) (leafIndex : LeafIndex)
    (message : Message) (parts : C.Party → Digest) :
    Tsig.answer hash st (.round2 i J leafIndex message parts) =
      answerRound2After hash st i J leafIndex message parts
        (Tsig.bottomOnce hash st (Tsig.treeOf leafIndex)) := rfl

/-- On held dealer keys the second signing round uses the dealer's answer with the bottom-tree
build supplied by `signAux`. -/
theorem signRequestAnswer_round2_eq_answerRound2After
    (hash : Tsig.Hash C (OracleComp (unifSpec + hs))) (held : Held C) (D : Coalition C)
    (stD : Tsig.SignerState C) (hkeys : ∀ i, i ∉ D.1 → held.keys i = some (stD.dealer.keys i))
    (corrupt : stD.corrupt = D.1) (st : SignState C) (i : C.Party) (J : C.Quorum)
    (leafIndex : LeafIndex) (message : Message) (parts : C.Party → Digest) :
    (fun r => (r.1, dealerStateOf stD r.2)) <$>
        simulateQ (keyImpl hash held)
          (signRequestAnswer hash.lanes D held.public st (.round2 i J leafIndex message parts)) =
      answerRound2After hash (dealerStateOf stD st) i J leafIndex message parts
        (signBottomAt hash held D stD st (Tsig.treeOf leafIndex)) := by
  by_cases hi : i ∈ D.1
  · simp only [signRequestAnswer, answerRound2After, hi, true_or, ite_true, simulateQ_pure,
      dealerStateOf, corrupt]
    exact map_pure _ _
  · rw [simulateQ_signRequestAnswer_round2 hash held D st i J leafIndex message parts _ (hkeys i hi)]
    by_cases hc : i ∈ D.1 ∨ i ∉ J.1 ∨ st.bound leafIndex ≠ some message
    · have hc' : i ∈ (dealerStateOf stD st).corrupt ∨ i ∉ J.1 ∨
          (dealerStateOf stD st).bound leafIndex ≠ some message := by
        simpa [dealerStateOf, corrupt] using hc
      simp only [answerRound2After, hc, hc', ite_true]
      exact map_pure _ _
    · have hc' : ¬ (i ∈ (dealerStateOf stD st).corrupt ∨ i ∉ J.1 ∨
          (dealerStateOf stD st).bound leafIndex ≠ some message) := by
        simpa [dealerStateOf, corrupt] using hc
      simp only [answerRound2After, signBottomAt, hc, hc', ite_false, bind_map_left]
      refine (map_bind _ _ _).trans ?_
      congr 1
      funext found
      obtain ⟨tree, st'⟩ := found
      rcases tree with _ | ⟨tree, ρ⟩
      · exact map_pure _ _
      · refine (map_bind _ _ _).trans ?_
        dsimp only [dealerStateOf]
        congr 1
        funext own
        refine (map_bind _ _ _).trans ?_
        rfl

/-- After the first build of bottom tree `b`, the build of `signAux` and the build
`Tsig.bottomOnce` of the dealer give the cached tree with no hash call. -/
theorem signBottomAt_eq_bottomOnce_of_cached (hash : Tsig.Hash C (OracleComp (unifSpec + hs)))
    (held : Held C) (D : Coalition C) (stD : Tsig.SignerState C) (st : SignState C)
    (b : Fin (2 ^ LAYER_HEIGHT)) (tree : Option (Tsig.BottomTree × Digest))
    (cached : st.trees b = some tree) :
    signBottomAt hash held D stD st b = Tsig.bottomOnce hash (dealerStateOf stD st) b := by
  have hD : (dealerStateOf stD st).trees b = some (tree.map Prod.fst) := by
    simp [dealerStateOf, cached]
  simp only [signBottomAt, signBottomOnce, cached, simulateQ_pure, map_pure, Tsig.bottomOnce, hD]

open EthLib.Cryptography.HashSig (HashSpec) in
/-- **First bottom-tree build agreement**. On held dealer keys, the first build by `signAux`
has the law of `Tsig.bottomOnce` where the held top tree and requested bottom tree are
settled dealer trees. -/
def BottomBuildAgrees (aes : Aes) : Prop :=
  ∀ (D : Coalition C) (held : Held C) (stD : Tsig.SignerState C) (st : SignState C)
    (b : Fin (2 ^ LAYER_HEIGHT)) (top gen : GenTree),
    (∀ i, i ∉ D.1 → held.keys i = some (stD.dealer.keys i)) →
    gameSeeds D held.keys = stD.dealer.seeds →
    heldParam D held.public = some stD.dealer.publicParam →
    heldTree D held.public .top = some top → heldTree D held.public (.bottom b) = some gen →
    top.toTop = stD.dealer.top → st.trees b = none →
      LawEq (fun w =>
          Settled w (dealerTree (hiddenHash (romHash C aes) D).toHash stD.dealer.publicParam
            stD.dealer.seeds .top) top ∧
          Settled w (dealerTree (hiddenHash (romHash C aes) D).toHash stD.dealer.publicParam
            stD.dealer.seeds (.bottom b)) gen)
        (signBottomAt (hiddenHash (romHash C aes) D).toHash held D stD st b)
        (Tsig.bottomOnce (hiddenHash (romHash C aes) D).toHash (dealerStateOf stD st) b)

end Signing

end ThresholdLeanXmss.Dkg.TreeGeneration
