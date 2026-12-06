module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Rows.TopRead
public import ThresholdLeanXmssDkg.Proofs.TopSigning.Rows.RowLog

/-!
# The padded rows of the dealer after the signing top tree

After the signing top tree, the chain of each row of the top tree is read-only with the chain end of
the signing top tree (`topTree_rows_readOnly`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput ofFnInOrder)
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} {D : Coalition C} {u : {n : KeyName C // Hidden D n} → Seed}
  (enc : TopX C D → HashInput) (Dset : Set HashInput)

/-- **The chains of the rows are read-only after the signing top tree**, with its chain ends. -/
theorem topTree_rows_readOnly (publicParam : PublicParam) (seeds : C.Term → Seed)
    (s : DeriveState {x : TopX C D // TopMatched D x}) (z : Tsig.TopTree × DeriveState {x : TopX C D // TopMatched D x})
    (hz : z ∈ support ((simulateQ (deriveIdealImpl Dset) (simulateQ (deriveRestrictImpl enc (TopMatched D))
      (simulateQ deriveOverImpl (Tsig.topTree (namedOver D u) publicParam seeds)))).run s))
    (j : Fin (2 ^ LAYER_HEIGHT)) (i : Fin V) :
    ∃ y, ReadOnlyAt enc (TopMatched D) Dset z.2
      (Tsig.F (namedOver D u) seeds (.chain .top (UInt32.ofNat j.val) i ⟨0, by decide⟩) >>=
        rowSteps D u publicParam .top (UInt32.ofNat j.val) i) y ∧ y.2.2 = z.1.chainEnds[j][i] :=
  chainEnds_readOnly_rows enc Dset publicParam seeds .top _ ((topTree_readOnly_parts enc Dset publicParam seeds s z hz).1 j) i

/-- **The padded rows of the dealer are two uniform tables** after the signing top tree, with its
chain ends, for the law of the output and of the log, before each continuation. -/
theorem dealerRows_uniform (Th : HashInput → HashOutput) (hn : C.n ≤ 32) (publicParam : BitVec 128)
    {w v : SeedPriv C} (hu : TopPlaceholders D w u)
    (z₁ : Tsig.TopTree × DeriveState {x : TopX C D // TopMatched D x})
    (hz₁ : z₁ ∈ support ((simulateQ (deriveIdealImpl (topDset D w))
        (simulateQ (deriveRestrictImpl (topEnc D v) (TopMatched D)) (simulateQ deriveOverImpl
          (Tsig.topTree (namedOver D u) (Tsig.lanes2 publicParam)
            (mergePriv D w (placePriv D u)).term)))).run ⟨baseCache Th, ∅, []⟩))
    {β : Type} (K : Vector (Vector (Digest × Digest × Digest) V) (2 ^ LAYER_HEIGHT) →
      OracleComp (DeriveSpec {x : TopX C D // TopMatched D x}) β) :
    (fun z => (z.1, z.2.log)) <$> (simulateQ (deriveIdealImpl (topDset D w))
        (ofFnInOrder (2 ^ LAYER_HEIGHT) (fun j => ofFnInOrder V fun i =>
          paddedRow D u (topEnc D v) (mergePriv D w (placePriv D u)).term (Tsig.lanes2 publicParam) .top
            (UInt32.ofNat j.val) i) >>= K)).run z₁.2 =ᵈ
      (do
        let first ← $ᵗ (Fin (2 ^ LAYER_HEIGHT) × Fin V → BitVec 128)
        let second ← $ᵗ (Fin (2 ^ LAYER_HEIGHT) × Fin V → BitVec 128)
        (fun z => (z.1, z.2.log)) <$> (simulateQ (deriveIdealImpl (topDset D w))
          (K (Vector.ofFn fun j => Vector.ofFn fun i =>
            (Tsig.lanes2 (first (j, i)), Tsig.lanes2 (second (j, i)), z₁.1.chainEnds[j][i])))).run z₁.2) :=
  paddedRows_uniform D u (topEnc D v) _ _ .top (2 ^ LAYER_HEIGHT) (fun j => UInt32.ofNat j.val)
    (fun j i => z₁.1.chainEnds[j][i]) z₁.2
    (fun j i => topTree_rows_readOnly (topEnc D v) (topDset D w) _ _ _ z₁ hz₁ j i)
    (fun j i => rowRead_noLogged (topEnc D v) hn hu _ .top _ i) K

end ThresholdLeanXmss.Dkg.TreeGeneration
