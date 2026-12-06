module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Masks.Trees

/-! # The hash operations independent of the mask columns -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace ThresholdLeanXmss.Dkg.TreeGeneration.TopMask

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec TopParts
open ThresholdLeanXmss.Tprf (lowHalf)
attribute [local instance] Classical.propDecidable
attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} {D : Coalition C} (E : Tables D) (out : Outside D)
  (f g : Columns (Slot D))

/-- Trees and bottom signing use the same hash on both tables. -/
structure Agree {m : Type → Type} (h k : Tsig.Hash C m) : Prop where
  lanes : h.lanes = k.lanes
  prf : h.prf = k.prf
  bottom : ∀ key x msg J, ¬ IsTopPoint x → h.mask key x msg J = k.mask key x msg J

private theorem read_outside (q : HashInput ⊕ Cell D)
    (h : ∀ y, q = .inr y → y ∉ Set.range (column D)) :
    readCell E (assemble D out f) q = readCell E (assemble D out g) q ∧
      q.elim E.bytes (assemble D out f) = q.elim E.bytes (assemble D out g) := by
  cases q with
  | inl b => exact ⟨rfl,rfl⟩
  | inr y => simp [readCell,assemble_other D out _ (h y rfl)]

private theorem prf_outside (seed : Seed) (x : Tsig.Point) (y : Cell D)
    (hy : prfCell D E.u E.enc seed x = .inr y) : y ∉ Set.range (column D) := by
  rintro ⟨sm,rfl⟩
  have h := prfCell_eq_inr hy
  cases h

private theorem bottom_outside (key : Seed) (x : Tsig.Point) (m : Message) (J : C.Quorum)
    (hx : ¬ IsTopPoint x) (y : Cell D) (hy : maskCell D E.u E.enc key x m J = .inr y) :
    y ∉ Set.range (column D) := by
  rintro ⟨⟨a,msg⟩,rfl⟩
  obtain ⟨_,_,he⟩ := maskCell_eq_inr hy
  have h := congrArg (fun t : TopX C D => t.2) he
  have heq := (Prod.mk.inj (Sum.inr.inj h)).1
  apply hx
  rw [← heq]
  cases a.val.2.2.1 <;> rfl

/-- Changing the mask columns preserves the recorded hash operations outside top masks. -/
theorem marked_agree : Agree (markedHash E (assemble D out f)) (markedHash E (assemble D out g)) where
  lanes := funext fun x => by rw [marked_lanes,marked_lanes]
  prf := funext fun seed => funext fun x => by
    rw [marked_prf,marked_prf]
    exact (read_outside E out f g _ (prf_outside E seed x)).1
  bottom key x msg J hx := by
    rw [marked_mask,marked_mask]
    exact (read_outside E out f g _ (bottom_outside E key x msg J hx)).1

/-- Changing the mask columns preserves the fixed hash operations outside top masks. -/
theorem value_agree : Agree (valueHash E (assemble D out f)) (valueHash E (assemble D out g)) where
  lanes := rfl
  prf := funext fun seed => funext fun x =>
    congrArg lowHalf (read_outside E out f g _ (prf_outside E seed x)).2
  bottom key x msg J hx := congrArg lowHalf (read_outside E out f g _ (bottom_outside E key x msg J hx)).2

section
variable {m : Type → Type} [Monad m] {h k : Tsig.Hash C m} (a : Agree h k)
include a

/-- The dealer's top tree uses only hash operations on which the hashes agree. -/
theorem Agree.top (P : PublicParam) (seeds : C.Term → Seed) :
    Tsig.topTree h P seeds = Tsig.topTree k P seeds := by
  obtain ⟨hl,hp,-⟩ := a
  cases h; cases k
  dsimp only at hl hp
  subst hl hp
  rfl

/-- Agreement outside top masks gives the same bottom tree, including a failed search. -/
theorem Agree.tree (d : Tsig.Dealer C) (b : Fin (2 ^ LAYER_HEIGHT)) :
    Tsig.bottomTree h d.publicParam d.seeds d.top b = Tsig.bottomTree k d.publicParam d.seeds d.top b := by
  obtain ⟨hl,hp,-⟩ := a
  cases h; cases k
  dsimp only at hl hp
  subst hl hp
  rfl

/-- Agreement outside top masks gives the same generated top tree. -/
theorem Agree.dealerTree (P : PublicParam) (seeds : C.Term → Seed) :
    dealerTree h P seeds .top = dealerTree k P seeds .top := by
  obtain ⟨hl,hp,-⟩ := a
  cases h; cases k
  dsimp only at hl hp
  subst hl hp
  rfl

/-- Agreement outside top masks gives the same ordinary signing answers and state. -/
theorem Agree.answer (st : Tsig.SignerState C) (r : Tsig.Request C) : Tsig.answer h st r = Tsig.answer k st r := by
  have he : ∀ keys i J x msg, ¬ IsTopPoint x → Tsig.eval h keys i J x msg = Tsig.eval k keys i J x msg := by
    intro keys i J x msg hx
    simp only [Tsig.eval, a.prf, a.bottom _ _ _ _ hx]
  have hb := a.tree st.dealer
  obtain ⟨hl,hp,-⟩ := a
  cases h; cases k
  dsimp only at hl hp
  subst hl hp
  cases r <;> simp (disch := simp [IsTopPoint]) only [Tsig.answer,Tsig.bottomOnce,Tsig.signRound2,
    Tsig.signCodeword,Tsig.commitment,Tsig.F,hb,he]

end
end ThresholdLeanXmss.Dkg.TreeGeneration.TopMask
