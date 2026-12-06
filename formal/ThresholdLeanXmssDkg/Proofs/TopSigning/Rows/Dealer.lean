module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Rows.Lift
public import ThresholdLeanXmssDkg.Proofs.TopSigning.Rows.Rows

/-!
# The padded rows of the dealer top tree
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

section Rest

variable {C : Committee} {m : Type → Type} [Monad m]

/-- **The rest of the dealer's top tree** contains its commitments and root after the rows are
known. -/
def dealerTopRest (hash : Tsig.Hash C m) (publicParam : PublicParam) (seeds : C.Term → Seed)
    (cpk : Vector (Vector (Digest × Digest × Digest) V) (2 ^ LAYER_HEIGHT)) : m GenTree := do
  let commitments ← ofFnInOrder (2 ^ LAYER_HEIGHT) fun k => do
    commitmentAt hash publicParam .top (UInt32.ofNat k.val)
      (← Tsig.F hash seeds (.randomizer .top (UInt32.ofNat k.val)))
  let unrooted : GenTree := ⟨cpk, commitments, ⟨0, 0⟩⟩
  let root ← Tsig.treeRoot hash publicParam .top unrooted.ends 0
  return { unrooted with root := root }

private theorem dealerTree_top (hash : Tsig.Hash C m) (publicParam : PublicParam) (seeds : C.Term → Seed) :
    dealerTree hash publicParam seeds .top =
      ofFnInOrder (2 ^ LAYER_HEIGHT) (fun k => ofFnInOrder V fun i =>
        chainRowAt hash publicParam seeds .top (UInt32.ofNat k.val) i) >>=
        dealerTopRest hash publicParam seeds :=
  rfl

end Rest

/-- Distinct top key indices have distinct unsigned integer encodings. -/
theorem topKey_injective : Function.Injective fun j : Fin (2 ^ LAYER_HEIGHT) => UInt32.ofNat j.val := by
  have hle : 2 ^ LAYER_HEIGHT ≤ 2 ^ 32 :=
    Nat.pow_le_pow_right (by norm_num) (by with_unfolding_all decide)
  intro a b h
  have e := congrArg UInt32.toNat h
  rw [UInt32.toNat_ofNat_of_lt' (lt_of_lt_of_le a.2 hle), UInt32.toNat_ofNat_of_lt' (lt_of_lt_of_le b.2 hle)] at e
  exact Fin.ext e

variable {C : Committee} (D : Coalition C) (u : {n : KeyName C // Hidden D n} → Seed)
  (enc : TopX C D → HashInput)

private theorem namedOver_treeRoot_noTopMask (publicParam : PublicParam) (layer : Layer)
    (ends : ℕ → Vector Digest V) (j : ℕ) :
    NoTopMaskRead D (Tsig.treeRoot (namedOver D u) publicParam layer ends j) :=
  noTopMaskRead_of_killed u (fun hash => Tsig.treeRoot hash publicParam layer ends j)
    (by simp only [Tsig.treeRoot, (agreeOffTopMask_topMaskKilled u).1])
    (Reduction.MapMonad.treeRoot_map_monad (simulateQ (topMaskKillImpl D)) (simulateQ_pure _)
      (simulateQ_bind _) _ publicParam layer ends j)

private theorem namedOver_dealerTopRest_noTopMask (publicParam : PublicParam) (seeds : C.Term → Seed)
    (cpk : Vector (Vector (Digest × Digest × Digest) V) (2 ^ LAYER_HEIGHT)) :
    NoTopMaskRead D (dealerTopRest (namedOver D u) publicParam seeds cpk) := by
  unfold dealerTopRest
  refine noTopMaskRead_bind (ofFnInOrder_isQueryBoundP_zero _ _ fun k =>
    noTopMaskRead_bind (namedOver_F_randomizer_noTopMask u seeds _ _) fun ρ _ =>
      namedOver_commitmentAt_noTopMask u publicParam _ _ ρ) fun _ _ => ?_
  exact noTopMaskRead_bind (namedOver_treeRoot_noTopMask D u _ _ _ _) fun _ _ => noTopMaskRead_pure _

private theorem samplePads_noTopMask :
    NoTopMaskRead D (samplePads : OracleComp (DeriveOverSpec (TopX C D)) (CellPadIndex C → Digest)) := by
  unfold samplePads
  exact (noTopMaskRead_map_iff _ _).2 (noTopMaskRead_liftM _)

/-- **The padded rows of the dealer top tree.** In the ideal world on the matched cells, from a
state where each matched top mask cell is fresh, the dealer top tree before a continuation that never
reads the top mask cells has the law of the padded rows before the rest of the tree, for the law of
the output and of the log. -/
private theorem dealerTree_top_pad (hn : C.n ≤ 32) {w : SeedPriv C} (hu : TopPlaceholders D w u)
    (publicParam : PublicParam) (T₀ : C.Term) (hT₀ : Hidden D (.term T₀)) {α : Type}
    (k : GenTree → OracleComp (DeriveOverSpec (TopX C D)) α) (hk : ∀ t, NoTopMaskRead D (k t))
    (s : DeriveState {x : TopX C D // TopMatched D x})
    (hs : ∀ y, IsMatchedTopMask D y → s.table y = none) :
    (fun w => (w.1, w.2.log)) <$> (simulateQ (deriveIdealImpl (topDset D w))
        (simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl
          (dealerTree (namedOver D u) publicParam (mergePriv D w (placePriv D u)).term .top >>= k)))).run s =ᵈ
      (fun w => (w.1, w.2.log)) <$> (simulateQ (deriveIdealImpl (topDset D w))
        (ofFnInOrder (2 ^ LAYER_HEIGHT) (fun j => ofFnInOrder V fun i =>
          paddedRow D u enc (mergePriv D w (placePriv D u)).term publicParam .top (UInt32.ofNat j.val) i) >>=
          fun cpk => simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl
            (dealerTopRest (namedOver D u) publicParam (mergePriv D w (placePriv D u)).term cpk >>= k)))).run s := by
  have e : simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl
        (dealerTree (namedOver D u) publicParam (mergePriv D w (placePriv D u)).term .top >>= k)) =
      ofFnInOrder (2 ^ LAYER_HEIGHT) (fun j => ofFnInOrder V fun i =>
        simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl
          (chainRowAt (namedOver D u) publicParam (mergePriv D w (placePriv D u)).term .top
            (UInt32.ofNat j.val) i))) >>=
        fun cpk => simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl
          (dealerTopRest (namedOver D u) publicParam (mergePriv D w (placePriv D u)).term cpk >>= k)) := by
    rw [dealerTree_top, bind_assoc, simulateQ_bind, simulateQ_bind,
      map_ofFnInOrder (simulateQ_isMonadHom _), map_ofFnInOrder (simulateQ_isMonadHom _)]
    simp only [map_ofFnInOrder (simulateQ_isMonadHom _)]
  rw [e]
  have hrest : ∀ cpk, IsQueryBoundP (simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl
      (dealerTopRest (namedOver D u) publicParam (mergePriv D w (placePriv D u)).term cpk >>= k)))
      (IsRestrictTopMask D) 0 := fun cpk =>
    noTopMaskRead_restrict enc _ (noTopMaskRead_bind (namedOver_dealerTopRest_noTopMask D u _ _ cpk) fun t _ => hk t)
  have hmask : ∀ T hT e i (mu : Fin CHAIN_LENGTH), (mu.val = 1 ∨ mu.val = 2) →
      IsMatchedTopMask D (termCell D T hT (.chain .top e i mu)) := fun _ _ _ _ _ hmu => ⟨rfl, hmu⟩
  refine treeRows_pad (D := D) (u := u) (enc := enc) hn hu publicParam .top (2 ^ LAYER_HEIGHT)
    (fun j => UInt32.ofNat j.val) topKey_injective T₀ hT₀ _ (fun j i t y hy => ?_) s
    (fun j i => ⟨hs _ (hmask _ _ _ _ _ (.inl rfl)), hs _ (hmask _ _ _ _ _ (.inr rfl))⟩)
  have hy' : IsMatchedTopMask D y := by
    obtain ⟨T, hT, hy | hy⟩ := hy
    · exact hy ▸ hmask _ _ _ _ _ (.inl rfl)
    · exact hy ▸ hmask _ _ _ _ _ (.inr rfl)
  convert OracleComp.IsQueryBoundP.of_imp (fun q (hq : q = .inr y) => by subst hq; exact hy') (hrest t)

/-- **The padded rows of the dealer side of `TopRowsMakeTopSwap`.** After the signing top tree,
the dealer top tree with the pads before a continuation that never reads the top mask cells has the
law of the padded rows before the rest of the tree, the pads and the continuation. -/
theorem dealerTop_pad (Th : HashInput → HashOutput) (hn : C.n ≤ 32) (publicParam : BitVec 128) (w v : SeedPriv C)
    (hu : TopPlaceholders D w u) (T₀ : C.Term) (hT₀ : Hidden D (.term T₀))
    (z₁ : Tsig.TopTree × DeriveState {x : TopX C D // TopMatched D x})
    (hz₁ : z₁ ∈ support ((simulateQ (deriveIdealImpl (topDset D w))
        (simulateQ (deriveRestrictImpl (topEnc D v) (TopMatched D)) (simulateQ deriveOverImpl
          (Tsig.topTree (namedOver D u) (Tsig.lanes2 publicParam)
            (mergePriv D w (placePriv D u)).term)))).run ⟨baseCache Th, ∅, []⟩))
    {β : Type} (rest : GenTree × (CellPadIndex C → Digest) → OracleComp (DeriveOverSpec (TopX C D)) β)
    (hrest : ∀ tv, NoTopMaskRead D (rest tv)) :
    (fun z => (z.1, z.2.log)) <$> (simulateQ (deriveIdealImpl (topDset D w))
        (simulateQ (deriveRestrictImpl (topEnc D v) (TopMatched D)) (simulateQ deriveOverImpl
          ((do
            let top ← dealerTree (namedOver D u) (Tsig.lanes2 publicParam)
              (mergePriv D w (placePriv D u)).term .top
            let pads ← samplePads
            pure (top, pads)) >>= rest)))).run z₁.2 =ᵈ
      (fun z => (z.1, z.2.log)) <$> (simulateQ (deriveIdealImpl (topDset D w))
        (ofFnInOrder (2 ^ LAYER_HEIGHT) (fun j => ofFnInOrder V fun i =>
          paddedRow D u (topEnc D v) (mergePriv D w (placePriv D u)).term (Tsig.lanes2 publicParam) .top
            (UInt32.ofNat j.val) i) >>=
          fun cpk => simulateQ (deriveRestrictImpl (topEnc D v) (TopMatched D)) (simulateQ deriveOverImpl
            (dealerTopRest (namedOver D u) (Tsig.lanes2 publicParam) (mergePriv D w (placePriv D u)).term cpk >>=
              fun top => samplePads >>= fun pads => rest (top, pads))))).run z₁.2 := by
  simp only [bind_assoc, pure_bind]
  exact dealerTree_top_pad D u (topEnc D v) hn hu (Tsig.lanes2 publicParam) T₀ hT₀ _
    (fun t => noTopMaskRead_bind (samplePads_noTopMask D) fun pads _ => hrest (t, pads)) z₁.2
    fun y hy => topTree_topMask_fresh D u (topEnc D v) _ _ _ _ _ y hy z₁ hz₁

end ThresholdLeanXmss.Dkg.TreeGeneration
