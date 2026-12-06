module

public import ThresholdLeanXmssDkg.Proofs.IdealProcess.Contracts

/-!
# Top signatures when building a bottom tree

After generating the bottom tree, the dealer signs its root under the top key. Agreement of
those signatures gives agreement of the first bottom-tree builds.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec

variable {C : Committee}

section Build

variable {m : Type → Type} [Monad m] (hash : Tsig.Hash C m)

/-- After generating the bottom tree, the dealer signs its root under top key `b`, obtains the
path and checks the top root. -/
def bottomTreeAfter (publicParam : PublicParam) (seeds : C.Term → Seed) (top : Tsig.TopTree)
    (b : Fin (2 ^ LAYER_HEIGHT)) (gen : GenTree) : m (Option Tsig.BottomTree) := do
  let some (randomizer, chainValues) ← otsSign hash.lanes publicParam (Tsig.thresholdPrf hash seeds)
      .top (UInt32.ofNat b.val) gen.root.toArray | return none
  let path ← Tsig.treePath hash publicParam .top top.ends b.val
  let signature : LayerSignature := ⟨randomizer, chainValues, path⟩
  let topRoot ← layerRoot hash.lanes publicParam .top b.val gen.root.toArray signature
  if topRoot ≠ some top.root then return none
  return some (gen.toBottom signature)

/-- A bottom tree of `KeyGen` is the bottom tree of the dealer in the generated form, then the top
signature of its root. -/
theorem bottomTree_eq_bind_dealerTree [LawfulMonad m] (publicParam : PublicParam)
    (seeds : C.Term → Seed) (top : Tsig.TopTree) (b : Fin (2 ^ LAYER_HEIGHT)) :
    Tsig.bottomTree hash publicParam seeds top b =
      dealerTree hash publicParam seeds (.bottom b) >>=
        bottomTreeAfter hash publicParam seeds top b := by
  simp only [Tsig.bottomTree, dealerTree, bottomTreeAfter, bind_assoc, pure_bind]
  rfl

end Build

section Law

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]

/-- A computation with a settled value `a` in each good world is the value `a` in each context. -/
theorem LawEq.bind_settled {good : World hs C → Prop} {α β : Type}
    {oa : OracleComp (unifSpec + StreamWorld hs C) α} {a : α}
    (settled : ∀ w, good w → Settled w oa a) (f : α → OracleComp (unifSpec + StreamWorld hs C) β) :
    LawEq good (oa >>= f) (f a) := by
  intro γ k w q hw
  rw [bind_assoc, law_bind', settled w hw, pure_bind]

/-- At a first build of bottom tree `b`, `Tsig.bottomOnce` of the dealer has the law of the top
signature of the generated part `gen`, in each world in which `gen` is the settled value of
`dealerTree` of bottom tree `b` on the values of the dealer. -/
theorem bottomOnce_lawEq_of_settled
    (hash : Tsig.Hash C (OracleComp (unifSpec + StreamWorld hs C))) (st : Tsig.SignerState C)
    (b : Fin (2 ^ LAYER_HEIGHT)) (gen : GenTree) (miss : st.trees b = none)
    {good : World hs C → Prop}
    (settled : ∀ w, good w →
      Settled w (dealerTree hash st.dealer.publicParam st.dealer.seeds (.bottom b)) gen) :
    LawEq good (Tsig.bottomOnce hash st b)
      (bottomTreeAfter hash st.dealer.publicParam st.dealer.seeds st.dealer.top b gen >>=
        fun tree => pure (tree, { st with trees := Function.update st.trees b (some tree) })) := by
  have h : Tsig.bottomOnce hash st b =
      dealerTree hash st.dealer.publicParam st.dealer.seeds (.bottom b) >>= fun gen =>
        bottomTreeAfter hash st.dealer.publicParam st.dealer.seeds st.dealer.top b gen >>=
          fun tree => pure (tree, { st with trees := Function.update st.trees b (some tree) }) := by
    simp only [Tsig.bottomOnce, miss, bottomTree_eq_bind_dealerTree, bind_assoc]
  rw [h]
  exact LawEq.bind_settled settled _

/-- After generation on held dealer keys, `topLayerSign` signs the bottom root and the build
supplies the path of top key `b`. -/
def topSignedAfter (hash : Tsig.Hash C (OracleComp (unifSpec + StreamWorld hs C)))
    (publicParam : PublicParam) (seeds : C.Term → Seed) (top : GenTree)
    (b : Fin (2 ^ LAYER_HEIGHT)) (gen : GenTree) :
    OracleComp (unifSpec + StreamWorld hs C) (Option Tsig.BottomTree) := do
  let some (randomizer, chainValues) ← topLayerSign hash publicParam seeds top b gen.root
    | return none
  let path ← Tsig.treePath hash publicParam .top top.ends b.val
  return some (gen.toBottom ⟨randomizer, chainValues, path⟩)

/-- The state of the dealer after a first build of `signAux` is the state of the dealer with the
build, with no opened value. -/
theorem dealerStateOf_update (stD : Tsig.SignerState C) (st : SignState C)
    (b : Fin (2 ^ LAYER_HEIGHT)) (tree : Option (Tsig.BottomTree × Digest)) :
    dealerStateOf stD { st with trees := Function.update st.trees b (some tree) } =
      { dealerStateOf stD st with
        trees := Function.update (dealerStateOf stD st).trees b (some (tree.map Prod.fst)) } := by
  unfold dealerStateOf
  congr 1
  funext b'
  by_cases h : b' = b
  · subst h
    simp
  · simp [Function.update_of_ne h]

/-- Before the first build, signing on held dealer keys has the law of `topSignedAfter` on the
held trees. The dealer state does not use the extra opened value. -/
private theorem signBottomAt_lawEq_topSignedAfter
    (hash : Tsig.Hash C (OracleComp (unifSpec + StreamWorld hs C))) (D : Coalition C)
    (held : Held C) (stD : Tsig.SignerState C) (st : SignState C) (b : Fin (2 ^ LAYER_HEIGHT))
    (publicParam : PublicParam) (top gen : GenTree)
    (hkeys : ∀ i, i ∉ D.1 → held.keys i = some (stD.dealer.keys i))
    (param : heldParam D held.public = some publicParam)
    (heldTop : heldTree D held.public .top = some top)
    (heldBottom : heldTree D held.public (.bottom b) = some gen) (miss : st.trees b = none)
    {good : World hs C → Prop} (up : ∀ w w', good w → w ≤ w' → good w') :
    LawEq good (signBottomAt hash held D stD st b)
      (topSignedAfter hash publicParam (gameSeeds D held.keys) top b gen >>= fun tree =>
        pure (tree, { dealerStateOf stD st with
          trees := Function.update (dealerStateOf stD st).trees b (some tree) })) := by
  have holders : ∀ T, (honestHolder D held.public T).isSome :=
    honestHolder_isSome D held.public fun i hi => by simp [Held.public, hkeys i hi]
  unfold signBottomAt topSignedAfter
  rw [simulateQ_signBottomOnce hash held D holders st b publicParam top gen miss param heldTop
    heldBottom]
  simp only [map_bind, bind_assoc]
  refine LawEq.bind up (LawEq.refl _ _) fun signature => ?_
  rcases signature with _ | ⟨randomizer, chainValues⟩
  · refine LawEq.of_eq ?_
    simp [dealerStateOf_update]
  · simp only [bind_assoc, pure_bind, map_bind, map_pure, dealerStateOf_update, Option.map_some]
    exact LawEq.drop _ _ _

/-- Equal laws in each context are symmetric. -/
theorem lawEq_symm {good : World hs C → Prop} {α : Type}
    {oa ob : OracleComp (unifSpec + StreamWorld hs C) α} (h : LawEq good oa ob) :
    LawEq good ob oa :=
  fun β k w q hw => (h β k w q hw).symm

/-- Equal laws in each context from a set of good worlds hold in each smaller set. -/
theorem lawEq_of_imp {good good' : World hs C → Prop} {α : Type}
    {oa ob : OracleComp (unifSpec + StreamWorld hs C) α} (h : LawEq good' oa ob)
    (imp : ∀ w, good w → good' w) : LawEq good oa ob :=
  fun β k w q hw => h β k w q (imp w hw)

end Law

section Agree

open EthLib.Cryptography.HashSig (HashSpec)

attribute [local instance] Classical.propDecidable

/-- **Top signature agreement**. When the dealer top tree is settled, signing the bottom root
on the opened values has the law of the dealer's one-time signature, path and root check. -/
def TopSignAfterAgrees (aes : Aes) : Prop :=
  ∀ (D : Coalition C) (publicParam : PublicParam) (seeds : C.Term → Seed) (top gen : GenTree)
    (b : Fin (2 ^ LAYER_HEIGHT)),
    LawEq (fun w => Settled w (dealerTree (hiddenHash (romHash C aes) D).toHash publicParam seeds
        .top) top)
      (topSignedAfter (hiddenHash (romHash C aes) D).toHash publicParam seeds top b gen)
      (bottomTreeAfter (hiddenHash (romHash C aes) D).toHash publicParam seeds top.toTop b gen)

/-- Agreement of the top signatures gives agreement in law of the first bottom-tree builds. -/
theorem bottomBuildAgrees_of_topSignAfter (aes : Aes) (agree : TopSignAfterAgrees (C := C) aes) :
    BottomBuildAgrees (C := C) aes := by
  intro D held stD st b top gen hkeys hseeds hparam heldTop heldBottom htop miss
  have up : ∀ w w' : World HashSpec C,
      (Settled w (dealerTree (hiddenHash (romHash C aes) D).toHash stD.dealer.publicParam
          stD.dealer.seeds .top) top ∧
        Settled w (dealerTree (hiddenHash (romHash C aes) D).toHash stD.dealer.publicParam
          stD.dealer.seeds (.bottom b)) gen) → w ≤ w' →
      (Settled w' (dealerTree (hiddenHash (romHash C aes) D).toHash stD.dealer.publicParam
          stD.dealer.seeds .top) top ∧
        Settled w' (dealerTree (hiddenHash (romHash C aes) D).toHash stD.dealer.publicParam
          stD.dealer.seeds (.bottom b)) gen) :=
    fun w w' h hw => ⟨h.1.mono hw, h.2.mono hw⟩
  have left := signBottomAt_lawEq_topSignedAfter (hiddenHash (romHash C aes) D).toHash D held stD st
    b stD.dealer.publicParam top gen hkeys hparam heldTop heldBottom miss up
  have dmiss : (dealerStateOf stD st).trees b = none := by simp [dealerStateOf, miss]
  have right := bottomOnce_lawEq_of_settled (hiddenHash (romHash C aes) D).toHash
    (dealerStateOf stD st) b gen dmiss (good := fun w =>
      Settled w (dealerTree (hiddenHash (romHash C aes) D).toHash stD.dealer.publicParam
          stD.dealer.seeds .top) top ∧
        Settled w (dealerTree (hiddenHash (romHash C aes) D).toHash stD.dealer.publicParam
          stD.dealer.seeds (.bottom b)) gen) fun w hw => hw.2
  have middle := LawEq.bind_left (lawEq_of_imp (good := fun w =>
      Settled w (dealerTree (hiddenHash (romHash C aes) D).toHash stD.dealer.publicParam
          stD.dealer.seeds .top) top ∧
        Settled w (dealerTree (hiddenHash (romHash C aes) D).toHash stD.dealer.publicParam
          stD.dealer.seeds (.bottom b)) gen)
    (agree D stD.dealer.publicParam stD.dealer.seeds top gen b) fun w hw => hw.1) fun tree => pure (tree, { dealerStateOf stD st with
      trees := Function.update (dealerStateOf stD st).trees b (some tree) })
  rw [hseeds] at left
  rw [htop] at middle
  exact left.trans (middle.trans (lawEq_symm right))

end Agree

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing
