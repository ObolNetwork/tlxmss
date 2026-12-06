module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.Rare
public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.RealUnread

/-!
# Agreement of the programmed dealer up to setup failures

Bounds for ambiguous openings, late discrepancies, early cells and conflicting writes control
the difference between the dealt game and the game with top sessions.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {C : Committee} {E : Type}

variable [Field E] [Algebra Bit E]
variable (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E) (circuits : RowCircuits)
  (settings : Settings) (ceremonies : ℕ)

/-- The sum of the setup failure bounds covers pre-vote discrepancies. The opening bound counts
each header that a commitment input can name. -/
private theorem coupleProgrammedRawMisses_le
    (e1 : TwoOpeningsRareTargets aes Th K circuits settings ceremonies)
    (e2 : LateOpeningRareRaw aes Th K circuits settings ceremonies)
    (e3 : EarlyCellRare aes Th K circuits settings ceremonies)
    (e4 : CellsCollideRare aes Th K circuits settings ceremonies)
    (D : Coalition C) (A : DkgForger HashSpec C E) (q : ℕ)
    (hq : DkgForgerHashBounded circuits settings ceremonies A q) :
    accepts (baseCache Th)
        ((fun z => z.2.2) <$> topForgeryGameRaw aes K circuits settings ceremonies D A) ≤
      coupleExtractTargetsError C q + coupleLateError D q + coupleEarlyError D q +
        coupleCollideError D q := by
  set G := topForgeryGameRaw aes K circuits settings ceremonies D A
  have hflags : ∀ f : CoupleFlags → Bool,
      (fun z => f z.2.1) <$> G =
        (fun z => f z.2) <$> topForgeryGameFlags aes K circuits settings ceremonies D A := by
    intro f
    rw [← topForgeryGameRaw_flags, Functor.map_map]
  have s1 := accepts_map_le_add (baseCache Th) G (fun z => z.2.2) (fun z => z.2.1.twoOpenings)
    (fun z => z.2.2 && !z.2.1.twoOpenings) (fun z hz => by
      cases h : z.2.1.twoOpenings <;> simp_all)
  have s2 := accepts_map_le_add (baseCache Th) G (fun z => z.2.2 && !z.2.1.twoOpenings)
    (fun z => z.2.1.early) (fun z => z.2.2 && !z.2.1.twoOpenings && !z.2.1.early) (fun z hz => by
      cases h : z.2.1.early <;> simp_all)
  have s3 := accepts_map_le_add (baseCache Th) G
    (fun z => z.2.2 && !z.2.1.twoOpenings && !z.2.1.early) (fun z => z.2.1.collide)
    (fun z => z.2.2 && !z.2.1.twoOpenings && !z.2.1.early && !z.2.1.collide) (fun z hz => by
      cases h : z.2.1.collide <;> simp_all)
  have b1 := e1 D A q hq
  have b2 := e2 D A q hq
  have b3 := e3 D A q hq
  have b4 := e4 D A q hq
  rw [hflags (·.twoOpenings)] at s1
  rw [hflags (·.early)] at s2
  rw [hflags (·.collide)] at s3
  linarith

/-- The pre-vote comparison and the setup failure bounds imply agreement for tests insensitive
to logged pair keys. -/
private theorem coupleProgrammedDealtTestIsTopLogged
    (upTo : CoupleRealIsTopUpToRaw aes Th K circuits settings ceremonies)
    (e1 : TwoOpeningsRareTargets aes Th K circuits settings ceremonies)
    (e2 : LateOpeningRareRaw aes Th K circuits settings ceremonies)
    (e3 : EarlyCellRare aes Th K circuits settings ceremonies)
    (e4 : CellsCollideRare aes Th K circuits settings ceremonies) :
    DealtTestIsTopLogged aes Th K circuits settings ceremonies := by
  intro test hcalls hpairs hlog D A q hq
  have h1 := coupleIdealIsReal aes K circuits settings ceremonies Th test hcalls D A q hq
  have h2 := upTo test hcalls hpairs hlog D A q hq
  have h3 := coupleProgrammedRawMisses_le aes Th K circuits settings ceremonies e1 e2 e3 e4 D A q hq
  have hsum := coupleErrorsTargets_le_seedCouplingError D q
  linarith

/-- Programming equivalence, independence from corrupt pair keys and the setup failure bounds
imply the joint comparison with top sessions. -/
theorem coupleProgrammedDealtJointIsTopTrees
    (lazy : SeedPhaseIsProgrammed aes Th K circuits settings ceremonies)
    (forger : ForgerIgnoresCorruptPairs aes K circuits settings ceremonies)
    (e1 : TwoOpeningsRareTargets aes Th K circuits settings ceremonies)
    (e2 : LateOpeningRareRaw aes Th K circuits settings ceremonies)
    (e3 : EarlyCellRare aes Th K circuits settings ceremonies)
    (e4 : CellsCollideRare aes Th K circuits settings ceremonies) :
    DealtJointIsTopTrees aes K circuits settings ceremonies Th :=
  dealtJointIsTopTrees_of_logged aes Th K circuits settings ceremonies
    (coupleProgrammedDealtTestIsTopLogged aes Th K circuits settings ceremonies
      (coupleRealIsTopUpToRaw_of_forger aes K circuits settings ceremonies Th lazy forger)
      e1 e2 e3 e4)

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing
