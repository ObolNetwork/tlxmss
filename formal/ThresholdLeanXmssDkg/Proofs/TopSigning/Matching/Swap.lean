module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Matching.Rows

/-!
# Agreement outside the top mask cells

Changing only the masks of top rows preserves the dealer's bottom trees and ordinary signing
answers.
-/

@[expose] public section

set_option autoImplicit false

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} {m : Type → Type} [Monad m]

/-- **A top mask point** is an interior chain position whose PRF value masks a top row. -/
def IsTopMask : Tsig.Point → Prop
  | .chain layer _ _ mu => layer = .top ∧ (mu.val = 1 ∨ mu.val = 2)
  | .randomizer _ _ => False

/-- **Agreement outside top masks** requires equal lane and mask functions and equal PRF values
away from the top mask points. -/
def AgreeOffTopMask (hash hash' : Tsig.Hash C m) : Prop :=
  hash.lanes = hash'.lanes ∧ hash.mask = hash'.mask ∧
    ∀ seed x, ¬ IsTopMask x → hash.prf seed x = hash'.prf seed x

variable {hash hash' : Tsig.Hash C m}

/-- Hashes that agree outside top masks give the same threshold value at every other point. -/
theorem F_congr_offTopMask (h : AgreeOffTopMask hash hash') (seeds : C.Term → Seed)
    {x : Tsig.Point} (hx : ¬ IsTopMask x) : Tsig.F hash seeds x = Tsig.F hash' seeds x := by
  have e : ∀ seed, hash.prf seed x = hash'.prf seed x := fun seed => h.2.2 seed x hx
  simp only [Tsig.F, e]

/-- The threshold PRF of the signing library uses only points outside the top masks. -/
theorem thresholdPrf_congr_offTopMask (h : AgreeOffTopMask hash hash') (seeds : C.Term → Seed) :
    Tsig.thresholdPrf hash seeds = Tsig.thresholdPrf hash' seeds := by
  have hF : ∀ x, ¬ IsTopMask x → Tsig.F hash seeds x = Tsig.F hash' seeds x :=
    fun x hx => F_congr_offTopMask h seeds hx
  have hR : ∀ layer e, Tsig.F hash seeds (.randomizer layer e) = Tsig.F hash' seeds (.randomizer layer e) :=
    fun layer e => hF _ (by simp [IsTopMask])
  funext publicParam address suffix
  cases address <;> simp (disch := simp [IsTopMask]) only [Tsig.thresholdPrf, hF, hR, h.1]

/-- Changing only top mask cells preserves the bottom tree result. -/
theorem bottomTree_congr_offTopMask (h : AgreeOffTopMask hash hash') (publicParam : PublicParam)
    (seeds : C.Term → Seed) (top : Tsig.TopTree) (b : Fin (2 ^ LAYER_HEIGHT)) :
    Tsig.bottomTree hash publicParam seeds top b = Tsig.bottomTree hash' publicParam seeds top b := by
  have hF : ∀ x, ¬ IsTopMask x → Tsig.F hash seeds x = Tsig.F hash' seeds x :=
    fun x hx => F_congr_offTopMask h seeds hx
  have hR : ∀ layer e, Tsig.F hash seeds (.randomizer layer e) = Tsig.F hash' seeds (.randomizer layer e) :=
    fun layer e => hF _ (by simp [IsTopMask])
  simp (disch := simp [IsTopMask]) only [Tsig.bottomTree, Tsig.chainRow, Tsig.commitment,
    Tsig.treeRoot, Tsig.treePath, hF, hR, thresholdPrf_congr_offTopMask h seeds, h.1]

private theorem eval_congr_offTopMask (h : AgreeOffTopMask hash hash') (keys : Tsig.Keys C) (i : C.Party)
    (J : C.Quorum) {x : Tsig.Point} (hx : ¬ IsTopMask x) (message : Message) :
    Tsig.eval hash keys i J x message = Tsig.eval hash' keys i J x message := by
  have e : ∀ seed, hash.prf seed x = hash'.prf seed x := fun seed => h.2.2 seed x hx
  simp only [Tsig.eval, e, h.2.1]

/-- Changing only top mask cells preserves the honest signature result. -/
theorem honestSignature_congr_offTopMask [LawfulMonad m] (h : AgreeOffTopMask hash hash')
    (dealer : Tsig.Dealer C) (leafIndex : LeafIndex) (message : Message) :
    Tsig.honestSignature hash dealer leafIndex message =
      Tsig.honestSignature hash' dealer leafIndex message := by
  simp only [Tsig.honestSignature, bottomTree_congr_offTopMask h, thresholdPrf_congr_offTopMask h,
    Tsig.treePath, h.1]

/-- Changing only top mask cells preserves ordinary operator answers. -/
theorem answer_congr_offTopMask (h : AgreeOffTopMask hash hash') (st : Tsig.SignerState C)
    (request : Tsig.Request C) : Tsig.answer hash st request = Tsig.answer hash' st request := by
  have hE : ∀ keys i J x message, ¬ IsTopMask x →
      Tsig.eval hash keys i J x message = Tsig.eval hash' keys i J x message :=
    fun keys i J x message hx => eval_congr_offTopMask h keys i J hx message
  have hR : ∀ seeds layer e,
      Tsig.F hash seeds (.randomizer layer e) = Tsig.F hash' seeds (.randomizer layer e) :=
    fun seeds layer e => F_congr_offTopMask h seeds (by simp [IsTopMask])
  have hER : ∀ keys i J layer e message, Tsig.eval hash keys i J (.randomizer layer e) message =
      Tsig.eval hash' keys i J (.randomizer layer e) message :=
    fun keys i J layer e message => hE keys i J _ message (by simp [IsTopMask])
  have hB := bottomTree_congr_offTopMask h
  cases hash
  cases hash'
  obtain ⟨hl, -, -⟩ := h
  dsimp only at hl
  subst hl
  cases request <;>
    simp (disch := simp [IsTopMask]) only [Tsig.answer, Tsig.bottomOnce, Tsig.signRound2,
      Tsig.signCodeword, Tsig.commitment, hB, hE, hER, hR]

end ThresholdLeanXmss.Dkg.TreeGeneration
