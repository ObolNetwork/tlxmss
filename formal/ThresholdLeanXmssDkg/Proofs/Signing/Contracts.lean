module

public import ThresholdLeanXmssDkg.Proofs.Signing.Sign
public import ThresholdLeanXmssDkg.Proofs.TreeGeneration.Natural

/-!
# The key calls of the signing oracle

`keyF` on the held keys is `F` of the seeds of the game, when each term has an honest holder with
keys.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {ι : Type} {hs : OracleSpec ι} {C : Committee}

/-! ## The signing under a map of monads -/

section Natural

variable {m n : Type → Type} [Monad m] [Monad n] {F : ∀ {α}, m α → n α}

/-- Mapping the underlying calls commutes with constructing the signing PRF. -/
theorem map_prfFrom (hF : Cslib.IsMonadHom m n F) (lanes : Array UInt64 → m Lanes4)
    (prf : Tsig.Point → m Digest) (publicParam : PublicParam) (address : Address)
    (suffix : Array UInt64) :
    F (prfFrom lanes prf publicParam address suffix) =
      prfFrom (fun x => F (lanes x)) (fun x => F (prf x)) publicParam address suffix := by
  cases address <;> simp only [prfFrom, hF.map_bind, hF.map_pure]

private theorem map_findFirst (hF : Cslib.IsMonadHom m n F) {κ β : Type} (trial : ℕ → κ)
    (test : κ → m (Option β)) :
    ∀ c fuel, F (Wots.findFirst trial test c fuel) =
      Wots.findFirst trial (fun k => F (test k)) c fuel
  | c, 0 => by simp only [Wots.findFirst, hF.map_pure]
  | c, fuel + 1 => by
    simp only [Wots.findFirst, hF.map_bind]
    congr 1
    funext x
    cases x <;> simp only [hF.map_pure, map_findFirst hF trial test (c + 1) fuel]

/-- A monad map commutes with the bounded codeword search, including failure. -/
theorem map_findCodeword (hF : Cslib.IsMonadHom m n F) (lanes : Array UInt64 → m Lanes4)
    (publicParam : PublicParam) (layer : Layer) (e : UInt32) (msg : Array UInt64)
    (base : Randomizer) (c fuel : ℕ) :
    F (Internal.findCodeword lanes publicParam layer e msg base c fuel) =
      Internal.findCodeword (fun x => F (lanes x)) publicParam layer e msg base c fuel := by
  simp only [Internal.findCodeword, hashTrials, map_findFirst hF, hF.map_map, hF.map_bind,
    hF.map_pure]

/-- Mapping each hash step commutes with walking a one-time signature chain. -/
theorem map_wotsChain (hF : Cslib.IsMonadHom m n F) {α : Type} {k : ℕ} (step : Fin k → α → m α)
    (start : ℕ) : ∀ steps (h : start + steps ≤ k) (value : α),
      F (Wots.chain step start steps h value) =
        Wots.chain (fun i x => F (step i x)) start steps h value
  | 0, _, value => by simp only [Wots.chain, hF.map_pure]
  | steps + 1, h, value => by
    simp only [Wots.chain, hF.map_bind, map_wotsChain hF step start steps]

/-- A monad map commutes with one-time signing when it maps both the hash and seed PRF. -/
theorem map_otsSign (hF : Cslib.IsMonadHom m n F) (lanes : Array UInt64 → m Lanes4)
    (publicParam : PublicParam) (prf : SeedPrf m) (layer : Layer) (e : UInt32)
    (msg : Array UInt64) :
    F (otsSign lanes publicParam prf layer e msg) =
      otsSign (fun x => F (lanes x)) publicParam (fun p a s => F (prf p a s)) layer e msg := by
  simp only [otsSign, Internal.otsSignTrials, randomizerBase, hF.map_bind, hF.map_pure]
  congr 1
  funext base
  rw [map_findCodeword hF]
  congr 1
  funext found
  rcases found with _ | ⟨rho, x⟩
  · simp only [hF.map_pure]
  · simp only [chainStarts, Xmss.chain, chainStep, hF.map_bind, hF.map_pure, map_ofFnInOrder hF,
      map_wotsChain hF, map_th hF]
    rfl

/-- A monad map commutes with signing a bottom root from its top key. -/
theorem map_topSignFrom (hF : Cslib.IsMonadHom m n F) (lanes : Array UInt64 → m Lanes4)
    (prf : Tsig.Point → m Digest) (publicParam : PublicParam) (top : GenTree)
    (b : Fin (2 ^ LAYER_HEIGHT)) (root : Digest) :
    F (topSignFrom lanes prf publicParam top b root) =
      topSignFrom (fun x => F (lanes x)) (fun x => F (prf x)) publicParam top b root := by
  simp only [topSignFrom, hF.map_bind, hF.map_pure, apply_ite F]
  congr 1
  funext ρ
  congr 1
  funext c
  split_ifs
  · rfl
  · congr 1
    funext v
    rw [map_findCodeword hF]
    congr 1
    funext found
    rcases found with _ | ⟨randomizer, x⟩
    · simp only [hF.map_pure]
    · simp only [hF.map_bind, hF.map_pure, map_ofFnInOrder hF]

/-- A monad map commutes with checking the opening and searching for a signing codeword. -/
theorem map_signCodeword (hF : Cslib.IsMonadHom m n F) (hash : Tsig.Hash C m)
    (publicParam : PublicParam) (c : Digest) (e : UInt32) (message : Message) (ρ : Digest) :
    F (Tsig.signCodeword hash publicParam c e message ρ) =
      Tsig.signCodeword (mapHash F hash) publicParam c e message ρ := by
  simp only [Tsig.signCodeword, Tsig.commitment, hF.map_bind, hF.map_pure, apply_ite F]
  congr 1
  funext v
  split_ifs
  · rfl
  · congr 1
    funext w
    exact map_findCodeword hF _ _ _ _ _ _ _ _

private theorem map_siblings (hF : Cslib.IsMonadHom m n F) {α : Type}
    (hash : Merkle.Position → α → α → m α) (leaves : ℕ → m α) :
    ∀ p k, F (Merkle.siblings hash leaves p k) =
      Merkle.siblings (fun p l r => F (hash p l r)) (fun j => F (leaves j)) p k
  | _, 0 => by simp only [Merkle.siblings, hF.map_pure]
  | p, k + 1 => by
    simp only [Merkle.siblings, Merkle.node, hF.map_bind, hF.map_pure, map_nodeGo hF,
      map_siblings hF hash leaves p.parent k]

/-- A monad map commutes with computing the Merkle authentication path. -/
theorem map_treePath (hF : Cslib.IsMonadHom m n F) (hash : Tsig.Hash C m)
    (publicParam : PublicParam) (layer : Layer) (ends : ℕ → Vector Digest V) (e : ℕ) :
    F (Tsig.treePath hash publicParam layer ends e) =
      Tsig.treePath (mapHash F hash) publicParam layer ends e := by
  unfold Tsig.treePath Merkle.path
  rw [map_siblings hF]
  simp only [nodeHash, otsLeafHash, map_th hF]
  rfl

end Natural

/-- The path of a tree reads only the lane calls of the hash calls. -/
private theorem treePath_of_lanes {m : Type → Type} [Monad m] (hash other : Tsig.Hash C m)
    (lanes : hash.lanes = other.lanes) :
    Tsig.treePath hash = Tsig.treePath other := by
  obtain ⟨_, _, _⟩ := hash
  obtain ⟨_, _, _⟩ := other
  subst lanes
  rfl

/-- The codeword search of the signing reads only the lane calls of the hash calls. -/
private theorem signCodeword_of_lanes {m : Type → Type} [Monad m] (hash other : Tsig.Hash C m)
    (lanes : hash.lanes = other.lanes) :
    Tsig.signCodeword hash = Tsig.signCodeword other := by
  obtain ⟨_, _, _⟩ := hash
  obtain ⟨_, _, _⟩ := other
  subst lanes
  rfl

/-- The top signature of the dealer is `topSignFrom` with `F` of the seeds. -/
private theorem topLayerSign_eq_topSignFrom {m : Type → Type} [Monad m] [LawfulMonad m]
    (hash : Tsig.Hash C m) (publicParam : PublicParam) (seeds : C.Term → Seed) (top : GenTree)
    (b : Fin (2 ^ LAYER_HEIGHT)) (root : Digest) :
    topLayerSign hash publicParam seeds top b root =
      topSignFrom hash.lanes (Tsig.F hash seeds) publicParam top b root := by
  simp only [topLayerSign, topSignFrom, commitmentAt, bind_assoc, pure_bind]
  -- The two sides differ only in the instance that decides the comparison of the commitments.
  congr 1

/-! ## The key calls on the held keys -/

/-- The key calls do not change a step of the game with no key call. -/
theorem simulateQ_keyImpl_lift (hash : Tsig.Hash C (OracleComp (unifSpec + hs))) (held : Held C)
    {α : Type} (oa : OracleComp (unifSpec + hs) α) :
    simulateQ (keyImpl hash held) (KeyM.lift (C := C) oa) = oa := by
  rw [KeyM.lift, liftComp_def]
  refine (QueryImpl.simulateQ_simulateQ_eq_of_apply (impl := QueryImpl.id' _) (fun t => ?_)
    oa).trans (simulateQ_id' oa)
  rcases t with n | x <;> rfl

/-- If every honest operator holds keys, each term has an honest holder. The term has threshold
size and the coalition is smaller. -/
theorem honestHolder_isSome (D : Coalition C) (pub : HeldPublic C)
    (keys : ∀ i, i ∉ D.1 → (pub.publicParam i).isSome) (T : C.Term) :
    (honestHolder D pub T).isSome := by
  have hcard : D.1.card < (C.holders T).card := by
    have hD := D.2
    have hT := T.2
    have ht := C.one_le_t
    rw [Committee.holders, Finset.card_compl, Fintype.card_fin, hT]
    simp only [Committee.n]
    omega
  obtain ⟨i, hi, hiD⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  rw [honestHolder, List.find?_isSome]
  exact ⟨i, List.mem_finRange i, by simp [hi, hiD, keys i hiD]⟩

/-- The honest holder of `keyF` on the public part of the held state is the holder of
`gameSeeds`. -/
private theorem honestHolder_public (D : Coalition C) (held : Held C) (T : C.Term) :
    honestHolder D held.public T =
      C.parties.find? fun i => i ∈ C.holders T ∧ i ∉ D.1 ∧ (held.keys i).isSome := by
  simp [honestHolder, Held.public]

/-- `keyF` on the held keys is `F` of `gameSeeds`, when each term has an honest holder with keys.
The hypothesis holds after the vote of the seed generation, because each honest operator then has
keys and each term has `t` holders and the coalition has at most `t - 1` operators. -/
private theorem simulateQ_keyF (hash : Tsig.Hash C (OracleComp (unifSpec + hs))) (held : Held C)
    (D : Coalition C) (holders : ∀ T, (honestHolder D held.public T).isSome) (x : Tsig.Point) :
    simulateQ (keyImpl hash held) (keyF D held.public x) =
      Tsig.F hash (gameSeeds D held.keys) x := by
  unfold keyF Tsig.F
  simp only [simulateQ_bind, simulateQ_pure, simulateQ_list_mapM]
  congr 1
  congr 1
  funext T
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 (holders T)
  have hfind : (C.parties.find? fun i => i ∈ C.holders T ∧ i ∉ D.1 ∧ (held.keys i).isSome) =
      some i := (honestHolder_public D held T).symm.trans hi
  obtain ⟨keys, hkeys⟩ : ∃ keys, held.keys i = some keys := by
    have := List.find?_some hfind
    simp only [decide_eq_true_eq] at this
    exact Option.isSome_iff_exists.1 this.2.2
  simp only [hi, gameSeeds, hfind, hkeys, keyPrf, Option.map_some, Option.getD_some]
  simp [keyImpl, hkeys]

/-- The key derivation of `signAux` on the held keys is `thresholdPrf` at `gameSeeds`. -/
private theorem simulateQ_prfFrom_keyF (hash : Tsig.Hash C (OracleComp (unifSpec + hs))) (held : Held C)
    (D : Coalition C) (holders : ∀ T, (honestHolder D held.public T).isSome)
    (publicParam : PublicParam) (address : Address) (suffix : Array UInt64) :
    simulateQ (keyImpl hash held) (prfFrom (fun x => KeyM.lift (hash.lanes x))
        (keyF D held.public) publicParam address suffix) =
      Tsig.thresholdPrf hash (gameSeeds D held.keys) publicParam address suffix := by
  refine (map_prfFrom (simulateQ_isMonadHom (keyImpl hash held)) _ _ _ _ _).trans ?_
  rw [thresholdPrf_eq_prfFrom]
  simp only [simulateQ_keyImpl_lift, simulateQ_keyF hash held D holders]

/-- The one-time signature of the honest operators in the forgery test of `signAux` on the held
keys is `otsSign` under `thresholdPrf` at `gameSeeds`, as in the forgery test of the dealer. -/
private theorem simulateQ_otsSign_keyF (hash : Tsig.Hash C (OracleComp (unifSpec + hs))) (held : Held C)
    (D : Coalition C) (holders : ∀ T, (honestHolder D held.public T).isSome)
    (publicParam : PublicParam) (layer : Layer) (e : UInt32) (msg : Array UInt64) :
    simulateQ (keyImpl hash held) (otsSign (fun x => KeyM.lift (hash.lanes x)) publicParam
        (prfFrom (fun x => KeyM.lift (hash.lanes x)) (keyF D held.public)) layer e msg) =
      otsSign hash.lanes publicParam (Tsig.thresholdPrf hash (gameSeeds D held.keys)) layer e msg := by
  refine (map_otsSign (simulateQ_isMonadHom (keyImpl hash held)) _ _ _ _ _ _).trans ?_
  simp only [simulateQ_keyImpl_lift, simulateQ_prfFrom_keyF hash held D holders]

/-- The top signature of `signAux` on the held keys is `topLayerSign` at `gameSeeds`. -/
private theorem simulateQ_topSignFrom_keyF (hash : Tsig.Hash C (OracleComp (unifSpec + hs)))
    (held : Held C) (D : Coalition C) (holders : ∀ T, (honestHolder D held.public T).isSome)
    (publicParam : PublicParam) (top : GenTree) (b : Fin (2 ^ LAYER_HEIGHT)) (root : Digest) :
    simulateQ (keyImpl hash held) (topSignFrom (fun x => KeyM.lift (hash.lanes x))
        (keyF D held.public) publicParam top b root) =
      topLayerSign hash publicParam (gameSeeds D held.keys) top b root := by
  refine (map_topSignFrom (simulateQ_isMonadHom (keyImpl hash held)) _ _ _ _ _ _).trans ?_
  rw [topLayerSign_eq_topSignFrom]
  simp only [simulateQ_keyImpl_lift, simulateQ_keyF hash held D holders]

/-- Round 2 of `signAux` on the held keys of operator `i` is `Tsig.signRound2` on its keys after
its own round-1 part, as in `Tsig.answer`. -/
private theorem simulateQ_keyedRound2 (hash : Tsig.Hash C (OracleComp (unifSpec + hs))) (held : Held C)
    (i : C.Party) (keys : Tsig.Keys C) (hkeys : held.keys i = some keys) (J : C.Quorum)
    (c : Digest) (leafIndex : LeafIndex) (message : Message) (parts : C.Party → Digest) :
    simulateQ (keyImpl hash held)
        (keyedRound2 hash.lanes i J keys.publicParam c leafIndex message parts) =
      (do
        let own ← Tsig.eval hash keys i J (.randomizer .bottom leafIndex) message
        Tsig.signRound2 hash keys i J c leafIndex message (Function.update parts i own)) := by
  have hF := simulateQ_isMonadHom (keyImpl hash held)
  have codeword : ∀ ρ, simulateQ (keyImpl hash held)
      (Tsig.signCodeword (publicStepHash hash.lanes) keys.publicParam c leafIndex message ρ) =
        Tsig.signCodeword hash keys.publicParam c leafIndex message ρ := by
    intro ρ
    refine (map_signCodeword hF _ _ _ _ _ _).trans ?_
    rw [signCodeword_of_lanes _ hash (funext fun x => simulateQ_keyImpl_lift hash held _)]
  unfold keyedRound2 Tsig.signRound2
  simp only [simulateQ_bind, simulateQ_keyedEval hash held i keys hkeys]
  congr 1
  funext own
  rw [codeword]
  congr 1
  funext found
  rcases found with _ | ⟨_, x⟩
  · simp
  · simp only [simulateQ_bind, simulateQ_pure, map_ofFnInOrder hF, apply_ite (simulateQ _),
      simulateQ_map, simulateQ_keyedEval hash held i keys hkeys]

/-- The path of `signAux` from its public lane calls is the path of the dealer. -/
private theorem simulateQ_treePath_publicStepHash (hash : Tsig.Hash C (OracleComp (unifSpec + hs)))
    (held : Held C) (publicParam : PublicParam) (layer : Layer) (ends : ℕ → Vector Digest V)
    (e : ℕ) :
    simulateQ (keyImpl hash held) (Tsig.treePath (publicStepHash hash.lanes) publicParam layer ends e) =
      Tsig.treePath hash publicParam layer ends e := by
  refine (map_treePath (simulateQ_isMonadHom (keyImpl hash held)) _ _ _ _ _).trans ?_
  rw [treePath_of_lanes _ hash (funext fun x => simulateQ_keyImpl_lift hash held _)]

/-- Building a held bottom tree produces the dealer's top signature with its randomizer opening
and Merkle path on the held trees and game seeds. -/
theorem simulateQ_signBottomOnce (hash : Tsig.Hash C (OracleComp (unifSpec + hs)))
    (held : Held C) (D : Coalition C) (holders : ∀ T, (honestHolder D held.public T).isSome)
    (st : SignState C) (b : Fin (2 ^ LAYER_HEIGHT)) (publicParam : PublicParam) (top gen : GenTree)
    (cache : st.trees b = none) (param : heldParam D held.public = some publicParam)
    (heldTop : heldTree D held.public .top = some top)
    (heldBottom : heldTree D held.public (.bottom b) = some gen) :
    simulateQ (keyImpl hash held) (signBottomOnce hash.lanes D held.public st b) =
      (do
        let signature ← topLayerSign hash publicParam (gameSeeds D held.keys) top b gen.root
        let tree ← match signature with
          | some (randomizer, chainValues) => do
              let ρ ← Tsig.F hash (gameSeeds D held.keys) (.randomizer .top (topKey b))
              let path ← Tsig.treePath hash publicParam .top top.ends b.val
              pure (some (gen.toBottom ⟨randomizer, chainValues, path⟩, ρ))
          | none => pure none
        pure (tree, { st with trees := Function.update st.trees b (some tree) })) := by
  unfold signBottomOnce
  simp only [cache, param, heldTop, heldBottom, simulateQ_bind,
    simulateQ_topSignFrom_keyF hash held D holders]
  congr 1
  funext signature
  rcases signature with _ | ⟨randomizer, chainValues⟩
  · simp
  · simp only [simulateQ_bind, simulateQ_pure, simulateQ_keyF hash held D holders,
      simulateQ_treePath_publicStepHash]

/-- Round 1 of `signAux` on the held keys of an operator is round 1 of `Tsig.answer` on its keys,
with the coalition in the place of the corrupt operators. -/
theorem simulateQ_signRequestAnswer_round1 (hash : Tsig.Hash C (OracleComp (unifSpec + hs)))
    (held : Held C) (D : Coalition C) (st : SignState C) (i : C.Party) (J : C.Quorum)
    (leafIndex : LeafIndex) (message : Message) (keys : Tsig.Keys C)
    (hkeys : held.keys i = some keys) :
    simulateQ (keyImpl hash held)
        (signRequestAnswer hash.lanes D held.public st (.round1 i J leafIndex message)) =
      (if i ∈ D.1 ∨ i ∉ J.1 ∨ (st.bound leafIndex).any (· ≠ message) then pure (none, st) else do
        let part ← Tsig.eval hash keys i J (.randomizer .bottom leafIndex) message
        pure (some part, { st with bound := Function.update st.bound leafIndex (some message) })) := by
  have hpublic : (held.public.publicParam i).isNone = false := by
    simp [Held.public, hkeys]
  simp only [signRequestAnswer, hpublic, Bool.false_eq_true, false_or]
  split_ifs
  · rfl
  · simp only [simulateQ_bind, simulateQ_pure, simulateQ_keyedEval hash held i keys hkeys]
    rfl

/-- Round 2 of `signAux` on the held keys of an operator is round 2 of `Tsig.answer` on its keys,
with the first build of the bottom tree of `signAux` in the place of `bottomOnce`. -/
theorem simulateQ_signRequestAnswer_round2 (hash : Tsig.Hash C (OracleComp (unifSpec + hs)))
    (held : Held C) (D : Coalition C) (st : SignState C) (i : C.Party) (J : C.Quorum)
    (leafIndex : LeafIndex) (message : Message) (parts : C.Party → Digest) (keys : Tsig.Keys C)
    (hkeys : held.keys i = some keys) :
    simulateQ (keyImpl hash held)
        (signRequestAnswer hash.lanes D held.public st (.round2 i J leafIndex message parts)) =
      (if i ∈ D.1 ∨ i ∉ J.1 ∨ st.bound leafIndex ≠ some message then pure (none, st) else do
        let (tree, st) ← simulateQ (keyImpl hash held)
          (signBottomOnce hash.lanes D held.public st (Tsig.treeOf leafIndex))
        match tree with
        | none => pure (none, st)
        | some (tree, _) => do
            let own ← Tsig.eval hash keys i J (.randomizer .bottom leafIndex) message
            let values ← Tsig.signRound2 hash keys i J tree.commitments[Tsig.keyOf leafIndex]
              leafIndex message (Function.update parts i own)
            pure (values, st)) := by
  have hpublic : held.public.publicParam i = some keys.publicParam := by
    simp [Held.public, hkeys]
  simp only [signRequestAnswer, hpublic]
  split_ifs
  · rfl
  · simp only [simulateQ_bind]
    congr 1
    funext found
    obtain ⟨tree, st'⟩ := found
    rcases tree with _ | ⟨tree, ρ⟩
    · rfl
    · simp only [simulateQ_bind, simulateQ_pure, simulateQ_keyedRound2 hash held i keys hkeys,
        bind_assoc]
      rfl

/-- The keyed forgery test agrees with the dealer's test on the held trees and game seeds when
the held keys implement the dealer calls. -/
theorem simulateQ_signTest (hash : Tsig.Hash C (OracleComp (unifSpec + hs))) (held : Held C)
    (D : Coalition C) (holders : ∀ T, (honestHolder D held.public T).isSome) (st : SignState C)
    (forgery : Tsig.Forgery) (publicParam : PublicParam) (top : GenTree)
    (param : heldParam D held.public = some publicParam)
    (heldTop : heldTree D held.public .top = some top) :
    simulateQ (keyImpl hash held) (signTest hash.lanes D held.public st forgery) =
      (do
        let verified ← verifyWith hash.lanes ⟨top.root, publicParam⟩ forgery.message
          forgery.signature
        let leafIndex := forgery.signature.leafIndex
        if (releasedAt D st leafIndex forgery.message).card < C.t then pure verified else do
          let (tree, _) ← simulateQ (keyImpl hash held)
            (signBottomOnce hash.lanes D held.public st (Tsig.treeOf leafIndex))
          match tree with
          | none => pure verified
          | some (tree, _) => do
              let ots ← otsSign hash.lanes publicParam (Tsig.thresholdPrf hash (gameSeeds D held.keys))
                .bottom leafIndex forgery.message.toArray
              match ots with
              | none => pure verified
              | some (randomizer, chainValues) => do
                  let path ← Tsig.treePath hash publicParam .bottom tree.ends leafIndex.toNat
                  let honest : Signature :=
                    ⟨leafIndex, ⟨randomizer, chainValues, path⟩, tree.topSignature⟩
                  pure (verified && decide (honest ≠ forgery.signature))) := by
  unfold signTest
  simp only [param, heldTop, simulateQ_bind, simulateQ_keyImpl_lift]
  congr 1
  funext verified
  simp only [apply_ite (simulateQ (keyImpl hash held)), simulateQ_pure, simulateQ_bind]
  split_ifs
  · rfl
  · congr 1
    funext found
    obtain ⟨tree, st'⟩ := found
    rcases tree with _ | ⟨tree, ρ⟩
    · rfl
    · simp only [simulateQ_bind, simulateQ_otsSign_keyF hash held D holders]
      congr 1
      funext ots
      rcases ots with _ | ⟨randomizer, chainValues⟩
      · rfl
      · simp only [simulateQ_bind, simulateQ_pure, simulateQ_treePath_publicStepHash]

end ThresholdLeanXmss.Dkg.TreeGeneration
