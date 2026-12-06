module

public import ThresholdLeanXmssDkg.Proofs.Dealer.HybridKeys
public import ThresholdLeanXmssDkg.Proofs.TopSigning.Rounds.Spare

/-!
# The dealer hybrid after seed generation

Consistent honest keys determine the dealer used by the forgery game. The comparison accounts
for disagreement after the seed vote and for failures of the seed coupling.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS sampleSeeds samplePairKeys

variable {C : Committee} {E : Type}

section Errors

variable (C) in
/-- **Echo error**. A counted or honest shared-key call can hit a hidden echo input, or
distinct hidden inputs can give the same digest. Each ordered pair of operators supplies at
most one such input. -/
def seedEchoError (q : ℕ) : ℝ :=
  ((2 * (q + C.n ^ 2) * C.n ^ 2 + C.n ^ 4 : ℕ) : ℝ) / 2 ^ 257

variable (C) in
/-- **Seed coupling error**. The bound combines ambiguous openings, late discrepancies, early
cells and conflicting writes. -/
def seedCouplingError (q : ℕ) : ℝ :=
  ((q ^ 2 + 2 * (q + C.n ^ 2) * (1 + termCount C) + 2 * q * C.n ^ 2 + C.n ^ 4 +
    seedGenSecrets C ^ 2 : ℕ) : ℝ) / 2 ^ 257

/-- The errors of the four parts add up to `seedFreeForgeryError`. -/
theorem seedEchoError_add_le (q : ℕ) :
    seedEchoError C q + 0 + 2 ^ LAYER_HEIGHT * searchFailure + seedCouplingError C q ≤
      seedFreeForgeryError C q := by
  unfold seedEchoError seedCouplingError seedFreeForgeryError
  have hN : 2 * (q + C.n ^ 2) * C.n ^ 2 + C.n ^ 4 +
      (q ^ 2 + 2 * (q + C.n ^ 2) * (1 + termCount C) + 2 * q * C.n ^ 2 + C.n ^ 4 +
        seedGenSecrets C ^ 2) =
      q ^ 2 + 2 * (q + C.n ^ 2) * (1 + termCount C + 2 * C.n ^ 2) + seedGenSecrets C ^ 2 := by
    ring
  rw [← hN]
  generalize (2 : ℝ) ^ 257 = d
  push_cast
  apply le_of_eq
  ring

end Errors

section Parts

variable [Field E] [Algebra Bit E]
variable (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E) (circuits : RowCircuits)
  (settings : Settings) (ceremonies : ℕ)

/-- **The seed phase event**. The vote is `true`, and two honest operators hold different
seeds, pair keys or parameters, or one honest operator holds keys and another holds none. -/
def SeedPhaseBad (D : Coalition C) {σ : Type} (z : σ × (C.Party → Option (Tsig.Keys C)) × Bool) :
    Prop :=
  z.2.2 = true ∧ (seedsDiffer D z.2.1 = true ∨ split D z.2.1 = true)

/-- **Ideal seed agreement**. For a forger with hash budget `q`, the probability of a
successful vote with inconsistent honest keys or unequal delivery is at most `seedEchoError
C q`. -/
def IdealSeedPhaseAgrees : Prop :=
  ∀ (D : Coalition C) (A : DkgForger HashSpec C E) (q : ℕ),
    DkgForgerHashBounded circuits settings ceremonies A q →
      (Pr{let z ← (simulateQ worldImpl (seedPhaseIdeal aes D A.net)).run' (baseCache Th, ∅)}[
        SeedPhaseBad D z]).toReal ≤ seedEchoError C q

/-- **Initial corruption log**. Corrupting the coalition from an empty state gives a log
related to `SignState.init` that releases exactly the coalition. -/
def CorruptLogStarts : Prop :=
  ∀ {ι : Type} {hs : OracleSpec ι} (H : Tsig.Hash C (OracleComp (unifSpec + hs))) (D : Coalition C)
    (st : Tsig.SignerState C), st.corrupt = ∅ →
    ∀ z ∈ support (((corruptCoalition H D).run st).run),
      LogRelated D SignState.init z.2 ∧
        ∀ leafIndex message i, i ∈ Tsig.signersAt z.2 leafIndex message → i ∈ D.1

/-- Corrupting the coalition from an empty state establishes the initial log relation and
releases exactly its members. -/
theorem corruptLogStarts : CorruptLogStarts (C := C) := by
  intro ι hs H D st hst z hz
  refine ⟨logRelated_corruptCoalition H D st hst z hz, fun leafIndex message i hi => ?_⟩
  rw [(signersAt_corruptCoalition H D st hst leafIndex message z hz).2] at hi
  exact hi

/-- **Start of the dealer hybrid**. The vote succeeds and the honest operators all hold
consistent keys. -/
def HybridStarts (D : Coalition C) {σ : Type} (z : σ × (C.Party → Option (Tsig.Keys C)) × Bool) :
    Prop :=
  z.2.2 = true ∧ seedsDiffer D z.2.1 = false ∧ split D z.2.1 = false ∧
    ∃ i, i ∉ D.1 ∧ (z.2.1 i).isSome

/-- The state of the dealer of the parameter `param`, the seeds `seeds`, the pair keys `pairs` and
the top tree `top` before the corruption. -/
def dealerStartState (param : PublicParam) (seeds : C.Term → Seed) (pairs : C.Pair → Seed)
    (top : Tsig.TopTree) : Tsig.SignerState C :=
  ⟨⟨param, seeds, pairs, top⟩, ∅, fun _ => none, fun _ => none⟩

/-- The dealt seed table uses the game seeds for terms the coalition holds and fresh seeds for
all other terms. -/
def dealtSeeds (D : Coalition C) (keys : C.Party → Option (Tsig.Keys C)) (fresh : C.Term → Seed) :
    C.Term → Seed :=
  fun T => if KnownTo D.1 T then gameSeeds D keys T else fresh T

/-- The dealt pair table uses the sampled keys for hidden pairs and the game keys for the other
pairs. -/
def dealtPairs (D : Coalition C) (keys : C.Party → Option (Tsig.Keys C)) (pairs : C.Pair → Seed) :
    C.Pair → Seed :=
  fun p => if Hidden D (.pair p) then pairs p else gamePairs D keys p

/-- **Dealer hybrid continuation**. On consistent delivery, construct the dealer of the dealt
keys, corrupt the coalition and run the ideal continuation with the guarded dealer and
corruption log. Otherwise return `false`. -/
def dealerHybridRest (D : Coalition C) (A : DkgForger HashSpec C E)
    (z : A.net.State × (C.Party → Option (Tsig.Keys C)) × Bool) :
    OracleComp (unifSpec + StreamWorld HashSpec C) Bool :=
  if HybridStarts D z then do
    let (state, keys, _) := z
    let fresh ← liftComp (sampleSeeds (C := C)) (unifSpec + StreamWorld HashSpec C)
    let pairs ← liftComp (samplePairKeys (C := C)) (unifSpec + StreamWorld HashSpec C)
    let dealt : C.Party → Option (Tsig.Keys C) := fun i => (keys i).map (ThresholdLeanXmss.Mpc.hiddenKeys D fresh pairs i)
    let top ← dealerTree (hiddenHash (romHash C aes) D).toHash (gameParam D keys)
      (dealtSeeds D keys fresh) .top
    let corrupt ← ((corruptCoalition (hiddenHash (romHash C aes) D).toHash D).run
      (dealerStartState (gameParam D keys) (dealtSeeds D keys fresh) (dealtPairs D keys pairs)
        top.toTop)).run
    let stD := keysDealerState D (gameParam D keys) (dealtSeeds D keys fresh) (dealtPairs D keys pairs)
      top
    (·.1) <$> (simulateQ (deliveredImpl publicRoles (hiddenHash (romHash C aes) D) circuits
      settings D ceremonies
      (dealerCeremonyParties (hiddenHash (romHash C aes) D) K circuits settings D
        (gameSeeds D (committed true dealt)) (gameSeeds D (committed true keys))
        (committed true keys))
      noBaseMonitor.tree
      (⟨(A.toCeremony (romHash C aes).toHash D).liftStreams.net,
        (A.toCeremony (romHash C aes).toHash D).liftStreams.main⟩ :
          CeremonyAdversary (StreamWorld HashSpec C) C E
            (dealerHybridAux aes D top (dealerStateOf stD SignState.init, corrupt.2))))
      (A.toCeremony (romHash C aes).toHash D).liftStreams.main).run
      ⟨state, ⟨committed true dealt, []⟩, seedsDiffer D dealt || split D (committed true dealt),
        (dealerStateOf stD SignState.init, corrupt.2)⟩
  else pure false

/-- The dealt forger uses the seed output and table in place of the emulated setup of
`dkgReductionTop`. -/
def dealtForger (D : Coalition C) (A : DkgForger HashSpec C E) (state : A.net.State)
    (keys : C.Party → Option (Tsig.Keys C)) (ok : Bool) (table : TableState C) : TopForger HashSpec C
    where
  main pub := (do
    let bottom ← liftTable (treePhase (C := C))
    let held := committed ok keys
    let data : Dealt C := ⟨pub.coalition, bottom, pub.top, fun _ => ⟨0, 0⟩⟩
    (simulateQ (forgerTopImpl (byteWorld aes) D K circuits settings ceremonies data (gameSeeds D held)
      held A) A.main).run' (ceremonySeedState D state keys ok ())).run' table

end Parts

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing
