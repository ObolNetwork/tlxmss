module

public import ThresholdLeanXmss.Proofs.Correctness.Statement
public import ThresholdLeanXmss.Proofs.Bytes.QuorumSign
public import ThresholdLeanXmss.Proofs.Bytes.TreeRefinement

/-!
# The honest signature verifies

With a fixed hash, `honestSignature` verifies under the root of the top tree of the dealer. The steps
are those of `verifyWith_keyGenWith_signWith` in `Proofs/Xmss/Correctness.lean` of EthLib, under
`dealerPrf`.
The top layer needs no step, since `bottomTree` checks the top signature against the top root.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Tsig

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

variable {C : Committee} (hash : Hash C Id)

/-- A built bottom tree has the root of its leaves, and its top signature leads to the top root. -/
theorem bottomTree_check {seeds : C.Term → Seed} {publicParam : PublicParam} {top : TopTree}
    {b : Fin (2 ^ LAYER_HEIGHT)} {tree : BottomTree}
    (h : (bottomTree hash publicParam seeds top b).run = some tree) :
    tree.root = (treeRoot hash publicParam .bottom tree.ends b.val).run ∧
      (layerRoot hash.lanes publicParam .top b.val tree.root.toArray tree.topSignature).run = some top.root := by
  unfold bottomTree at h
  rw [Id.run_bind, HashSig.ofFnInOrder_run, Id.run_bind, HashSig.ofFnInOrder_run, Id.run_bind,
    Id.run_bind] at h
  split at h
  · rw [Id.run_bind, Id.run_bind] at h
    split at h
    · exact absurd h (by simp)
    · rename_i hcheck
      rw [Id.run_pure, Option.some.injEq] at h
      subst h
      exact ⟨rfl, not_not.mp hcheck⟩
  · exact absurd h (by simp)

/-- The honest signature verifies. With a fixed hash, each signature of `honestSignature`
verifies under `pk = (root of the top tree, P)`. -/
theorem verify_honestSignature (dealer : Dealer C) {leafIndex : LeafIndex} {message : Message} {σ : Signature}
    (h : (honestSignature hash dealer leafIndex message).run = some σ) :
    (verifyWith hash.lanes ⟨dealer.top.root, dealer.publicParam⟩ message σ).run = true := by
  unfold honestSignature at h
  rw [Id.run_bind] at h
  split at h
  · rename_i tree htree
    obtain ⟨hcpk, -⟩ := bottomTree_some hash htree
    obtain ⟨hroot, htop⟩ := bottomTree_check hash htree
    rw [Id.run_bind] at h
    split at h
    · rename_i randomizer chainValues hots
      rw [Id.run_bind, Id.run_pure, Option.some.injEq] at h
      subst h
      have hdiv : (treeOf leafIndex).val = leafIndex.toNat / 2 ^ LAYER_HEIGHT := rfl
      have hb := layerRoot_of_otsSign (f := fun x => (hash.lanes x).run) (e := leafIndex.toNat)
        (sig := ⟨randomizer, chainValues, (treePath hash dealer.publicParam .bottom tree.ends leafIndex.toNat).run⟩)
        (by rw [UInt32.ofNat_toNat]; exact hots)
      have hfold : (fold hash.lanes dealer.publicParam .bottom leafIndex.toNat
          (otsPublicLeaf hash.lanes dealer.publicParam (thresholdPrf hash dealer.seeds) .bottom
            (UInt32.ofNat leafIndex.toNat)).run
          (treePath hash dealer.publicParam .bottom tree.ends leafIndex.toNat).run).run = tree.root := by
        rw [treePath_bottom hash dealer leafIndex.toNat (treeOf leafIndex) rfl tree hcpk, hdiv,
          path_build_run, hroot, treeRoot_bottom hash dealer _ tree hcpk, value_build_run, hdiv,
          ← Nat.shiftRight_eq_div_pow]
        exact fold_path (f := fun x => (hash.lanes x).run) (prf := dealerPrf hash dealer) leafIndex.toNat
      exact verify_of_layerRoot (f := fun x => (hash.lanes x).run) (hb.trans (congrArg some hfold)) htop
    · exact absurd h (by simp)
  · exact absurd h (by simp)

end ThresholdLeanXmss.Tsig
