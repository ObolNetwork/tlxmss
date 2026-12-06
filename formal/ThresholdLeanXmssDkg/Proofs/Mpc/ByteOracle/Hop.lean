module

public import ThresholdLeanXmssDkg.Proofs.Mpc.CeremonyGames.Contracts
public import ThresholdLeanXmssDkg.Proofs.Mpc.HiddenKeys.KeyBadGame
public import ThresholdLeanXmssDkg.Proofs.Mpc.ByteOracle.Naturality

/-!
# The hop to the byte oracle with the hash term of its events

`keyHitError` has one named summand for each event that raises the flag of the byte world in a game
where the operators hold the keys of the seed generation.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {C : Committee} {E : Type}

/-! ## The hash term -/

/-- The table names the parameter, each term and each pair. -/
def hitNames (C : Committee) : ℕ := prssKeyCount C + 1

/-- A counted call at a keyed cell of a value of the table. -/
def keyGuessTerm (C : Committee) (q : ℕ) : ℝ := ((hitNames C * q : ℕ) : ℝ) / 2 ^ 256

/-- The held-key budget counts term seeds and pair keys at each operator and includes `zeroSeed`
for missing keys. -/
def heldKeyCount (C : Committee) : ℕ := C.n * (termCount C + C.n) + 1

/-- An honest call under a held key that is no placeholder and is a value of the table. -/
def keyKnownTerm (C : Committee) : ℝ := ((hitNames C * heldKeyCount C : ℕ) : ℝ) / 2 ^ 256

/-- Two names of the table with one value. -/
def keyTableTerm (C : Committee) : ℝ := (((hitNames C).choose 2 : ℕ) : ℝ) / 2 ^ 256

/-- Two pairs of the seed generation with equal parts, so with one derivation input. -/
def pairPartsTerm (C : Committee) : ℝ := (((C.n.choose 2).choose 2 : ℕ) : ℝ) / 2 ^ 256

/-- Two terms of the seed generation with equal parts. A hidden term has two hidden parts. -/
def termPartsTerm (C : Committee) : ℝ := (((termCount C).choose 2 : ℕ) : ℝ) / 2 ^ 512

/-- A counted call at the derivation input of a hidden key, which has two hidden parts. -/
def deriveGuessTerm (C : Committee) (q : ℕ) : ℝ := ((q * prssKeyCount C : ℕ) : ℝ) / 2 ^ 512

/-- A counted call at the digest input of the shared seeds of two honest operators. -/
def digestGuessTerm (C : Committee) (q : ℕ) : ℝ := ((q * (C.n * C.n) : ℕ) : ℝ) / 2 ^ 256

/-- A fresh key of the dealer equal to a value of the table. It is no event of the game. The proof
answers the cells of the table from a separate table, and a call of the dealer under a fresh key
equal to a value of the table has two answers. -/
def dealerKeyTerm (C : Committee) : ℝ := ((hitNames C * prssKeyCount C : ℕ) : ℝ) / 2 ^ 256

/-- The seed-hit bound sums the guess bounds for commitments, term cells and pair cells at the
coalition's query budget. -/
def seedHitTerm (C : Committee) (q : ℕ) : ℝ :=
  ((q + C.n * (2 * C.n + 1) : ℕ) : ℝ) * ((C.n : ℝ) * C.n * (2 ^ 256 : ℝ)⁻¹) +
    ((q + C.n * termCount C : ℕ) : ℝ) * ((termCount C : ℝ) * (2 ^ 256 : ℝ)⁻¹ ^ C.t) +
    ((q + C.n * C.n : ℕ) : ℝ) * ((C.n.choose 2 : ℝ) * (2 ^ 256 : ℝ)⁻¹)

/-- The resampling of the seed phase through the ideal seed phase. It pays two times a counted
call at a hidden cell (`seedHitTerm`) and two times two hidden cells with one input
(`hiddenCellsError`), and one time a counted call at a hidden echo cell or two hidden echo cells
with one digest (`seedPhaseIdealCountedError`). -/
def seedRouteTightTerm (C : Committee) (q : ℕ) : ℝ :=
  2 * (hiddenCellsError C + seedHitTerm C q) + seedPhaseIdealCountedError C q

/-- **Key-hit error**. The bound sums the guess, known-key and seed-hiding errors when operators
hold the keys of seed generation. -/
def keyHitError (C : Committee) (q : ℕ) : ℝ :=
  keyGuessTerm C q + keyKnownTerm C + keyTableTerm C + pairPartsTerm C + termPartsTerm C +
    deriveGuessTerm C q + digestGuessTerm C q + seedRouteTightTerm C q

/-- **Ideal key-hit error**. Add the dealer key term to the key-hit error of the real process.
-/
def idealKeyHitError (C : Committee) (q : ℕ) : ℝ := keyHitError C q + dealerKeyTerm C

attribute [local irreducible] keyHitError idealKeyHitError

/-! ## The hop of a game from the bound of its flag -/

/-- If the byte streams realize the hidden-stream game, the flag probability and the AES stream
advantage bound the change in acceptance. -/
private theorem streamGap_le_of_flag (aes : Aes) (cache : HashSpec.QueryCache) (D : Coalition C)
    (byte : OracleComp (unifSpec + HashSpec) Bool)
    (game : Hash C (OracleComp (unifSpec + StreamWorld HashSpec C)) →
      OracleComp (unifSpec + StreamWorld HashSpec C) Bool)
    (natural : accepts cache byte =
      accepts cache (simulateQ (byteStreamImpl aes) (game (hiddenHash (romHash C aes) D))))
    (ε : ℝ)
    (bad : (Pr{let z ← (simulateQ (byteKeyImpl aes)
        (game (hiddenHash (romHash C aes) D))).run (KeyState.init cache)}[z.2.bad = true]).toReal ≤
      ε) :
    streamGap cache byte (game (hiddenHash (romHash C aes) D)) ≤
      ε + streamAdvantage aes (romHash C aes) cache D game := by
  have h₁ := streamGap_le_keyGap_add_streamAdvantage aes cache D byte game
  have h₂ := keyGap_byteStreamImpl_le aes cache (game (hiddenHash (romHash C aes) D))
  rw [keyGap, ← natural] at h₂
  unfold keyGap at h₁
  linarith

/-! ## Guess bounds for ceremony games -/

section Open

variable [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
variable (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E) (F : MpcFamily C) (keyed : F.KeyCellsFree)
  (mode : ReshareMode) (sessions : ℕ)

/-- **Ceremony hit bound**. With the specified monitor and query budget, the probability that
the guess run accepts is at most `keyHitError C q`. -/
def MpcHitBounded
    (monitor : Coalition C → (C.Party → Option (Tsig.Keys C)) → F.Request →
      (C.Party → Option F.Out) → OracleComp (unifSpec + StreamWorld HashSpec C) Bool) : Prop :=
  C.n ≤ 32 → ∀ (D : Coalition C) (X : KeyedAux HashSpec F)
      (A : MpcAdversary HashSpec F E (X.toAux (romHash C aes).toHash)) (q : ℕ),
      MpcHashBounded mode sessions A q →
        (Pr{let b ← guessRun aes (seedPhase (hiddenHash (romHash C aes) D) D A.liftStreams.net)
              (sessionMainPhase aes K F mode sessions D (monitor D) A)
              (fun x n => Hidden D n ∧ LiveName D (committed x.2.2 x.2.1) n)
              (fun x => agreeVal D (committed x.2.2 x.2.1))
              (fun x => HonestAgree D (committed x.2.2 x.2.1))
              (KeyState.init (baseCache Th))}[b = true]).toReal ≤
          keyHitError C q

/-- **Ideal hit bound**. With the specified query budget, the ideal guess run accepts with
probability at most `idealKeyHitError C q`. -/
def IdealHitBounded : Prop :=
  C.n ≤ 32 → ∀ (D : Coalition C) (X : KeyedAux HashSpec F)
      (A : MpcAdversary HashSpec F E (X.toAux (romHash C aes).toHash)) (q : ℕ),
      MpcHashBounded mode sessions A q →
        (Pr{let b ← guessRun aes (dealtSeedPhase aes D A.liftStreams.net)
              (idealMainPhase aes K F mode sessions D A)
              (fun y n => Hidden D n ∧ LiveName D (committed y.1.2.2 y.1.2.1) n)
              (fun y => agreeVal D (committed y.1.2.2 y.1.2.1))
              (fun y => HonestAgree D (committed y.1.2.2 y.1.2.1))
              (KeyState.init (baseCache Th))}[b = true]).toReal ≤
          idealKeyHitError C q

include keyed in
/-- The flag of the byte world on the ideal game is at most its guess run. -/
private theorem bad_le_guessRun_ideal (D : Coalition C) (X : KeyedAux HashSpec F)
    (A : MpcAdversary HashSpec F E (X.toAux (romHash C aes).toHash)) :
    Pr{let z ← (simulateQ (byteKeyImpl aes)
        (mpcIdealGame F (hiddenHash (romHash C aes) D) K mode D sessions
          A.liftStreams)).run (KeyState.init (baseCache Th))}[z.2.bad = true] ≤
      Pr{let b ← guessRun aes (dealtSeedPhase aes D A.liftStreams.net)
          (idealMainPhase aes K F mode sessions D A)
          (fun y n => Hidden D n ∧ LiveName D (committed y.1.2.2 y.1.2.1) n)
          (fun y => agreeVal D (committed y.1.2.2 y.1.2.1))
          (fun y => HonestAgree D (committed y.1.2.2 y.1.2.1))
          (KeyState.init (baseCache Th))}[b = true] := by
  have heq : mpcIdealGame F (hiddenHash (romHash C aes) D) K mode D sessions
      A.liftStreams = dealtSeedPhase aes D A.liftStreams.net >>=
        idealMainPhase aes K F mode sessions D A := by
    simp only [mpcIdealGame, dealtSeedPhase, bind_assoc, pure_bind]
    rfl
  rw [heq]
  refine bad_le_guessRun aes _ _ _ _ _ (dealtSeedPhase_noStream aes D A)
    (fun y hy => ?_) _ (fun _ => rfl) rfl
  obtain ⟨hinj, hagree⟩ := agreeVal_spec hy
  exact ⟨hinj, reach_map _ (reach_simulateQ_run MainOk _ (fun t ht s =>
    deliveredImpl_streamLinked aes F keyed mode sessions D _ _ _
      (dealerParties_streamLinked aes K F keyed mode D _ _ _ _ _
        (keysAgree_live hagree)) A t ht s)
    _ (reach_liftStreams_main A) _) fun _ _ => trivial⟩

end Open

/-! ## The three hops -/

section Hops

variable [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
variable (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E) (F : MpcFamily C) (keyed : F.KeyCellsFree)
  (mode : ReshareMode) (sessions : ℕ)

include keyed in
omit [DecidableEq E] in
/-- The real game's hit bound and AES stream advantage bound its change in acceptance. -/
theorem mpcGame_streamGap_le
    (hit : MpcHitBounded aes Th K F mode sessions fun _ => noMonitor)
    (operators : C.n ≤ 32) (D : Coalition C)
    (X : KeyedAux HashSpec F) (A : MpcAdversary HashSpec F E (X.toAux (romHash C aes).toHash))
    (q : ℕ) (budget : MpcHashBounded mode sessions A q) :
    streamGap (baseCache Th) (mpcGame F (romHash C aes) K mode D sessions A)
        (mpcGame F (hiddenHash (romHash C aes) D) K mode D sessions
          A.liftStreams) ≤
      keyHitError C q + streamAdvantage aes (romHash C aes) (baseCache Th) D
        (fun h => mpcGame F h K mode D sessions A.liftStreams) := by
  refine streamGap_le_of_flag aes (baseCache Th) D _
    (fun h => mpcGame F h K mode D sessions A.liftStreams)
    (mpcGame_byteNatural aes Th K F mode sessions D X A) _ ?_
  refine le_trans (ENNReal.toReal_mono (prEvent_ne_top _) ?_) (hit operators D X A q budget)
  exact bad_le_guessRun_session aes Th K F keyed mode sessions D _
    (fun _ _ _ _ _ => reach_pure trivial) X A _

include keyed in
omit [DecidableEq E] in
/-- The fault game's hit bound and AES stream advantage bound its change in acceptance. -/
private theorem mpcFaultGame_streamGap_le
    (hit : MpcHitBounded aes Th K F mode sessions
      fun D => (wrongOutput (hiddenHash (romHash C aes) D).toHash D))
    (operators : C.n ≤ 32) (D : Coalition C)
    (X : KeyedAux HashSpec F) (A : MpcAdversary HashSpec F E (X.toAux (romHash C aes).toHash))
    (q : ℕ) (budget : MpcHashBounded mode sessions A q) :
    streamGap (baseCache Th) (mpcFaultGame F (romHash C aes) K mode D sessions A)
        (mpcFaultGame F (hiddenHash (romHash C aes) D) K mode D sessions
          A.liftStreams) ≤
      keyHitError C q + streamAdvantage aes (romHash C aes) (baseCache Th) D
        (fun h => mpcFaultGame F h K mode D sessions A.liftStreams) := by
  refine streamGap_le_of_flag aes (baseCache Th) D _
    (fun h => mpcFaultGame F h K mode D sessions A.liftStreams)
    (mpcFaultGame_byteNatural aes Th K F mode sessions D X A) _ ?_
  refine le_trans (ENNReal.toReal_mono (prEvent_ne_top _) ?_) (hit operators D X A q budget)
  exact bad_le_guessRun_session aes Th K F keyed mode sessions D _
    (wrongOutput_streamLinked aes D) X A _

include keyed in
omit [DecidableEq E] in
/-- The ideal game's hit bound and AES stream advantage bound its change in acceptance. -/
private theorem mpcIdealGame_streamGap_le
    (hit : IdealHitBounded aes Th K F mode sessions)
    (operators : C.n ≤ 32) (D : Coalition C)
    (X : KeyedAux HashSpec F) (A : MpcAdversary HashSpec F E (X.toAux (romHash C aes).toHash))
    (q : ℕ) (budget : MpcHashBounded mode sessions A q) :
    streamGap (baseCache Th) (mpcIdealGame F (romHash C aes) K mode D sessions A)
        (mpcIdealGame F (hiddenHash (romHash C aes) D) K mode D sessions
          A.liftStreams) ≤
      idealKeyHitError C q + streamAdvantage aes (romHash C aes) (baseCache Th) D
        (fun h => mpcIdealGame F h K mode D sessions A.liftStreams) := by
  refine streamGap_le_of_flag aes (baseCache Th) D _
    (fun h => mpcIdealGame F h K mode D sessions A.liftStreams)
    (mpcIdealGame_byteNatural aes Th K F mode sessions D X A) _ ?_
  exact le_trans (ENNReal.toReal_mono (prEvent_ne_top _)
    (bad_le_guessRun_ideal aes Th K F keyed mode sessions D X A))
    (hit operators D X A q budget)

end Hops

/-! ## The byte forms of the two claims -/

section Byte

variable [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] [SampleableType E]
variable (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E) (F : MpcFamily C) (keyed : F.KeyCellsFree)
  (mode : ReshareMode) (sessions : ℕ)

include keyed in
/-- `MpcCorrectnessHidden` on the byte oracle for a keyed oracle `Aux`, with the fixed error, the new
hash term and the PRF advantage of AES on the game. -/
theorem mpcCorrectness_keyedHit
    (wrongHit : MpcHitBounded aes Th K F mode sessions
      fun D => (wrongOutput (hiddenHash (romHash C aes) D).toHash D))
    (sep : F.Separated) (operators : C.n ≤ 32) (D : Coalition C)
    (X : KeyedAux HashSpec F)
    (A : MpcAdversary HashSpec F E (X.toAux (romHash C aes).toHash)) (q : ℕ)
    (budget : MpcHashBounded mode sessions A q) :
    accepts (baseCache Th) (mpcFaultGame F (romHash C aes) K mode D sessions A) ≤
      mpcCorrectnessError F E sessions q + keyHitError C q +
        streamAdvantage aes (romHash C aes) (baseCache Th) D
          (fun h => mpcFaultGame F h K mode D sessions A.liftStreams) := by
  have h := MpcCorrectnessHidden.byte aes Th K F mode sessions
    (mpcCorrectnessHidden aes Th K F sep mode sessions) sep operators D
    _ A q budget
  have h₃ := mpcFaultGame_streamGap_le aes Th K F keyed mode sessions wrongHit operators
     D X A q budget
  linarith

include keyed in
/-- `MpcSecurityHidden` on the byte oracle for a keyed oracle `Aux`, with the fixed error, the new hash
term of each of the two games and the PRF advantage of AES on each of the two games. -/
theorem mpcSecurity_keyedHit
    (realHit : MpcHitBounded aes Th K F mode sessions
      fun _ => noMonitor)
    (idealHit : IdealHitBounded aes Th K F mode sessions)
    (sep : F.Separated) (opens : F.OpensOutput Th) (operators : C.n ≤ 32) (D : Coalition C)
    (X : KeyedAux HashSpec F)
    (A : MpcAdversary HashSpec F E (X.toAux (romHash C aes).toHash)) (q : ℕ)
    (budget : MpcHashBounded mode sessions A q) :
    |accepts (baseCache Th) (mpcGame F (romHash C aes) K mode D sessions A) -
        accepts (baseCache Th)
          (mpcIdealGame F (romHash C aes) K mode D sessions A)| ≤
      mpcSecurityError F E sessions q + keyHitError C q +
        idealKeyHitError C q +
        streamAdvantage aes (romHash C aes) (baseCache Th) D
          (fun h => mpcGame F h K mode D sessions A.liftStreams) +
        streamAdvantage aes (romHash C aes) (baseCache Th) D
          (fun h => mpcIdealGame F h K mode D sessions A.liftStreams) := by
  have h := abs_sub_le_add_gaps
    (a := accepts (baseCache Th) (mpcGame F (romHash C aes) K mode D sessions A))
    (b := accepts (baseCache Th)
      (mpcIdealGame F (romHash C aes) K mode D sessions A))
    (mpcSecurityHidden aes Th K F mode sessions sep opens operators D _ A
      q budget)
  have h₁ := mpcGame_streamGap_le aes Th K F keyed mode sessions realHit operators
    D X A q budget
  have h₂ := mpcIdealGame_streamGap_le aes Th K F keyed mode sessions idealHit
    operators D X A q budget
  unfold streamGap at h₁ h₂
  linarith

end Byte

end ThresholdLeanXmss.Mpc
