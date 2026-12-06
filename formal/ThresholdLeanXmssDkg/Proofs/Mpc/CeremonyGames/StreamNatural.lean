module

public import ThresholdLeanXmssDkg.Proofs.Mpc.CeremonyGames.StreamHops
public import ThresholdLeanXmssDkg.Proofs.Mpc.CeremonyGames.StreamKeys

/-!
# The key gap of the session games from two bounds

The key gap of a game is at most the flag of the byte world (`keyGap_byteStreamImpl_le`) when the
game on the byte oracle is the game with the hidden streams whose streams come from the byte oracle.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {C : Committee} {E : Type}

/-! ## The streams of the byte oracle on the hidden hash -/

/-- The streams of the byte oracle undo `liftStreams`. -/
theorem simulateQ_byteStreamImpl_liftStreams (aes : Aes) {α : Type}
    (oa : OracleComp (unifSpec + HashSpec) α) :
    simulateQ (byteStreamImpl (C := C) aes) (Dkg.liftStreams oa) = oa := by
  unfold Dkg.liftStreams
  rw [QueryImpl.simulateQ_simulateQ_eq_of_apply (impl := QueryImpl.id' _) ?_ oa, simulateQ_id']
  rintro (n | x) <;> simp [byteStreamImpl]

/-- With the streams of the byte oracle, a stream of the hidden hash is the stream of the byte
hash. -/
private theorem simulateQ_byteStreamImpl_hiddenStream (aes : Aes) (D : Coalition C) (name : KeyName C)
    (key : Seed) (ρ idx position : ℕ) :
    simulateQ (byteStreamImpl (C := C) aes)
        ((hiddenHash (romHash C aes) D).stream name key ρ idx position) =
      (romHash C aes).stream name key ρ idx position := by
  by_cases h : Hidden D name
  · simp [hiddenHash, h, byteStreamImpl]
  · simp only [hiddenHash, h, ite_false]
    exact simulateQ_byteStreamImpl_liftStreams aes _

/-- The hash calls of the DKG `hash` after the map `F`. -/
def mapDkgHash {m n : Type → Type} (F : ∀ {α}, m α → n α) (hash : Hash C m) : Hash C n where
  lanes x := F (hash.lanes x)
  prf seed x := F (hash.prf seed x)
  mask key x message J := F (hash.mask key x message J)
  commit phase i j reveal := F (hash.commit phase i j reveal)
  derive phase kind parts := F (hash.derive phase kind parts)
  sharedKeys phase keys := F (hash.sharedKeys phase keys)
  copy values := F (hash.copy values)
  history values := F (hash.history values)
  digest salt history := F (hash.digest salt history)
  coinKey tag label values := F (hash.coinKey tag label values)
  expand key index := F (hash.expand key index)
  voteSeed publicParam := F (hash.voteSeed publicParam)
  voteTop leaves root := F (hash.voteTop leaves root)
  voteBottom b tree := F (hash.voteBottom b tree)
  stream name key ρ idx position := F (hash.stream name key ρ idx position)

/-- The streams of the byte oracle turn the hidden hash into the byte hash. -/
theorem mapDkgHash_hiddenHash (aes : Aes) (D : Coalition C) :
    mapDkgHash (simulateQ (byteStreamImpl (C := C) aes)) (hiddenHash (romHash C aes) D) =
      romHash C aes := by
  have hs := simulateQ_byteStreamImpl_hiddenStream (C := C) aes D
  simp only [mapDkgHash, hs]
  simp only [hiddenHash, simulateQ_byteStreamImpl_liftStreams]

/-! ## The ceremony games -/

section Keyed

variable [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
variable (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E) (F : MpcFamily C)
  (mode : ReshareMode) (sessions : ℕ)

variable {F} in
/-- The game `game` on the byte oracle accepts as the game with the hidden streams whose streams
come from the byte oracle. -/
def ByteNatural (game : MpcGameFamily F E) : Prop :=
  ∀ (D : Coalition C) (X : KeyedAux HashSpec F)
    (A : MpcAdversary HashSpec F E (X.toAux (romHash C aes).toHash)),
    accepts (baseCache Th) (game (romHash C aes) D A) =
      accepts (baseCache Th)
        (simulateQ (byteStreamImpl aes) (game (hiddenHash (romHash C aes) D) D A.liftStreams))

variable {F} in
omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
/-- A game is natural when the streams of the byte oracle turn the game with the hidden streams
into the game on the byte oracle. -/
theorem byteNatural_of_eq (game : MpcGameFamily F E)
    (h : ∀ (D : Coalition C) (X : KeyedAux HashSpec F)
      (A : MpcAdversary HashSpec F E (X.toAux (romHash C aes).toHash)),
      simulateQ (byteStreamImpl aes) (game (hiddenHash (romHash C aes) D) D A.liftStreams) =
        game (romHash C aes) D A) :
    ByteNatural aes Th game := fun D X A => by rw [h D X A]

end Keyed

/-! ## The honest run -/

section Honest

variable [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
variable (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E) (F : MpcFamily C)
  (mode : ReshareMode)

/-- Each test of the honest run on the byte oracle accepts as the test of the honest run with the
hidden streams whose streams come from the byte oracle. -/
def HonestByteNatural : Prop :=
  ∀ (tree : F.Request) (test : SessionOutputs F → Bool),
    accepts (baseCache Th) (test <$> honestSession F (romHash C aes) K mode tree) =
      accepts (baseCache Th) (simulateQ (byteStreamImpl aes)
        (test <$> honestSession F (hiddenHash (romHash C aes) noCoalition) K mode tree))

/-- The flag of the byte world on each test of the honest run is at most the term of two names
that use one key. -/
def HonestKeyBadBounded : Prop :=
  ∀ (tree : F.Request) (test : SessionOutputs F → Bool),
    (Pr{let z ← (simulateQ (byteKeyImpl aes)
        (test <$> honestSession F (hiddenHash (romHash C aes) noCoalition) K mode
          tree)).run (KeyState.init (baseCache Th))}[z.2.bad = true]).toReal ≤
      prssRandHashError C 0

omit [Fintype E] [DecidableEq E] in
/-- `HonestKeyGapBounded` from the naturality and the bound of the flag of the honest run. -/
private theorem honestKeyGapBounded_of_natural (natural : HonestByteNatural aes Th K F mode)
    (bad : HonestKeyBadBounded aes Th K F mode) :
    HonestKeyGapBounded aes Th K F mode := by
  intro tree test
  have h := keyGap_byteStreamImpl_le aes (baseCache Th)
    (test <$> honestSession F (hiddenHash (romHash C aes) noCoalition) K mode tree)
  rw [keyGap, ← natural tree test] at h
  exact h.trans (bad tree test)

omit [DecidableEq E] in
/-- `MpcCompletenessByte` from the naturality and the bound of the flag of the honest run. -/
theorem mpcCompletenessByte_of_natural (natural : HonestByteNatural aes Th K F mode)
    (bad : HonestKeyBadBounded aes Th K F mode) : MpcCompletenessByte aes Th K F mode :=
  mpcCompletenessByte_of_keyGap aes Th K F mode
    (honestKeyGapBounded_of_natural aes Th K F mode natural bad)

end Honest

end ThresholdLeanXmss.Mpc
