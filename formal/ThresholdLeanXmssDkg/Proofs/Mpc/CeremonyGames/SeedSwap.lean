module

public import ThresholdLeanXmssDkg.Proofs.Mpc.CeremonyGames.SeedAgree

/-!
# Replacing hidden seeds with fresh draws

The setup privacy step of Goyal and Song bounds the change in acceptance when hidden term seeds
and honest pair keys change to fresh values.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open EthLib.Cryptography.Hash.Keccak (digestEquiv Lanes4)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}

/-- The hidden values of a second draw replace the hidden values of a first draw. -/
theorem hiddenKeys_hiddenKeys (D : Coalition C) (fresh fresh' : C.Term → Seed)
    (pairs pairs' : C.Pair → Seed) (i : C.Party) (keys : Tsig.Keys C) :
    hiddenKeys D fresh pairs i (hiddenKeys D fresh' pairs' i keys) =
      hiddenKeys D fresh pairs i keys := by
  obtain ⟨publicParam, seed, pairKey⟩ := keys
  simp only [hiddenKeys, dealtKeys, Tsig.Keys.mk.injEq, true_and]
  constructor
  · funext T
    split_ifs <;> rfl
  · funext j
    split_ifs <;> simp_all

/-- `hiddenKeys_hiddenKeys` for the keys of an operator that can lack keys. -/
theorem map_hiddenKeys_hiddenKeys (D : Coalition C) (fresh fresh' : C.Term → Seed)
    (pairs pairs' : C.Pair → Seed) (i : C.Party) (keys : Option (Tsig.Keys C)) :
    Option.map (hiddenKeys D fresh pairs i) (Option.map (hiddenKeys D fresh' pairs' i) keys) =
      Option.map (hiddenKeys D fresh pairs i) keys := by
  cases keys <;> simp [hiddenKeys_hiddenKeys]

/-- Two draws of the same two computations change place in law. -/
private theorem coins_swap {α β γ : Type} (x : ProbComp α) (y : ProbComp β)
    (R : α → β → α → β → ProbComp γ) :
    (x >>= fun a => y >>= fun b => x >>= fun a' => y >>= fun b' => R a b a' b') =ᵈ
      (x >>= fun a => y >>= fun b => x >>= fun a' => y >>= fun b' => R a' b' a b) := by
  have middle : ∀ F : α → β → α → β → ProbComp γ,
      (x >>= fun a => y >>= fun b => x >>= fun a' => y >>= fun b' => F a b a' b') =ᵈ
        (x >>= fun a => x >>= fun a' => y >>= fun b => y >>= fun b' => F a b a' b') :=
    fun F => EvalDistEq.bind_right x fun a =>
      EvalDistEq.bind_bind_swap y x fun b a' => y >>= fun b' => F a b a' b'
  have inner : (x >>= fun a => x >>= fun a' => y >>= fun b => y >>= fun b' => R a b a' b') =ᵈ
      (x >>= fun a => x >>= fun a' => y >>= fun b => y >>= fun b' => R a b' a' b) :=
    EvalDistEq.bind_right x fun a => EvalDistEq.bind_right x fun a' =>
      EvalDistEq.bind_bind_swap y y fun b b' => R a b a' b'
  have outer : (x >>= fun a => x >>= fun a' => y >>= fun b => y >>= fun b' => R a b' a' b) =ᵈ
      (x >>= fun a => x >>= fun a' => y >>= fun b => y >>= fun b' => R a' b' a b) :=
    EvalDistEq.bind_bind_swap x x fun a a' => y >>= fun b => y >>= fun b' => R a b' a' b
  exact ((middle R).trans inner).trans (outer.trans (middle fun a b a' b' => R a' b' a b).symm)

section Runs

variable (hash : Hash C (OracleComp (unifSpec + hs))) (F : MpcFamily C) (mode : ReshareMode)
  (D : Coalition C) (sessions : ℕ)

variable {F} in
/-- A phase with a fresh seed at each term that the coalition lacks and a fresh pair key at each
pair of two honest operators in place of the values of `phase`. -/
def resampledPhase {σ : Type}
    (phase : OracleComp (unifSpec + hs) (σ × (C.Party → Option (Tsig.Keys C)) × Bool)) :
    OracleComp (unifSpec + hs) (σ × (C.Party → Option (Tsig.Keys C)) × Bool) := do
  let z ← phase
  let fresh ← liftComp (sampleSeeds (C := C)) (unifSpec + hs)
  let pairs ← liftComp (samplePairKeys (C := C)) (unifSpec + hs)
  pure (z.1, fun i => (z.2.1 i).map (hiddenKeys D fresh pairs i), z.2.2)

/-- `shadowGameRun` after the phase `phase` in place of the seed generation and its vote. -/
def shadowRunFrom {X : MpcAux hs F} (A : MpcAdversary hs F E X)
    (phase : OracleComp (unifSpec + hs) (A.net.State × (C.Party → Option (Tsig.Keys C)) × Bool))
    (program : (dealer seeds : C.Term → Seed) → (C.Party → Option (Tsig.Keys C)) → ℕ → F.Request →
      OracleComp (unifSpec + hs) (C.Party → PartyM hs C E RealSpec F.Out)) :
    OracleComp (unifSpec + hs) (Bool × SessionState F A.net.State X.State) := do
  let (state, keys, ok) ← phase
  let fresh ← liftComp (sampleSeeds (C := C)) (unifSpec + hs)
  let pairs ← liftComp (samplePairKeys (C := C)) (unifSpec + hs)
  let shadow : C.Party → Option (Tsig.Keys C) := fun i => (keys i).map (hiddenKeys D fresh pairs i)
  (simulateQ (mpcImpl publicRoles hash mode D sessions
    (program (gameSeeds D (committed ok keys)) (gameSeeds D (committed ok shadow))
      (committed ok shadow))
    noMonitor A) A.main).run (seedGenState D state keys ok X.init)

/-- `dealtMpcGameRun` after the phase `phase` in place of the seed generation and its vote. -/
def dealtRunFrom {X : MpcAux hs F} (A : MpcAdversary hs F E X)
    (phase : OracleComp (unifSpec + hs) (A.net.State × (C.Party → Option (Tsig.Keys C)) × Bool))
    (program : (dealer seeds : C.Term → Seed) → (C.Party → Option (Tsig.Keys C)) → ℕ → F.Request →
      OracleComp (unifSpec + hs) (C.Party → PartyM hs C E RealSpec F.Out)) :
    OracleComp (unifSpec + hs) (Bool × SessionState F A.net.State X.State) := do
  let (state, keys, ok) ← phase
  let fresh ← liftComp (sampleSeeds (C := C)) (unifSpec + hs)
  let pairs ← liftComp (samplePairKeys (C := C)) (unifSpec + hs)
  let dealt : C.Party → Option (Tsig.Keys C) := fun i => (keys i).map (hiddenKeys D fresh pairs i)
  (simulateQ (mpcImpl publicRoles hash mode D sessions
    (program (gameSeeds D (committed ok dealt)) (gameSeeds D (committed ok keys))
      (committed ok keys))
    noMonitor A) A.main).run (seedGenState D state dealt ok X.init)

end Runs

section Swap

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]
variable (hash : Hash C (OracleComp (unifSpec + StreamWorld hs C))) (F : MpcFamily C)
  (mode : ReshareMode) (D : Coalition C) (sessions : ℕ)

variable {F} in
/-- Two draws of the coins change place in law in the proof world. -/
theorem run_coins_swap {α β γ : Type} (x : ProbComp α) (y : ProbComp β) (w : World hs C)
    (k : α → β → α → β → OracleComp (unifSpec + StreamWorld hs C) γ) :
    (simulateQ worldImpl (liftComp x _ >>= fun a => liftComp y _ >>= fun b =>
      liftComp x _ >>= fun a' => liftComp y _ >>= fun b' => k a b a' b')).run w =ᵈ
    (simulateQ worldImpl (liftComp x _ >>= fun a => liftComp y _ >>= fun b =>
      liftComp x _ >>= fun a' => liftComp y _ >>= fun b' => k a' b' a b)).run w := by
  simp only [simulateQ_bind, StateT.run_bind, run_liftComp_coins, bind_map_left]
  exact coins_swap x y fun a b a' b' => (simulateQ worldImpl (k a b a' b')).run w

variable [Field E] [Algebra Bit E] (K : Constants C E)

/-- The game with the emulated runs on shadow seeds, with a second fresh draw in place of the held
values after the seed generation and its vote. -/
def resampledShadowGame {X : MpcAux (StreamWorld hs C) F}
    (A : MpcAdversary (StreamWorld hs C) F E X) :
    OracleComp (unifSpec + StreamWorld hs C) Bool :=
  (·.1) <$> shadowRunFrom hash F mode D sessions A
    (resampledPhase D (seedPhase hash D A.net)) (emulatedSessionParties F hash K mode D)

/-- The ceremony game with the emulated runs, with a second fresh draw in place of the held values
after the seed generation and its vote. -/
def resampledEmulatedGame {X : MpcAux (StreamWorld hs C) F}
    (A : MpcAdversary (StreamWorld hs C) F E X) :
    OracleComp (unifSpec + StreamWorld hs C) Bool :=
  (·.1) <$> dealtRunFrom hash F mode D sessions A
    (resampledPhase D (seedPhase hash D A.net)) (emulatedSessionParties F hash K mode D)

end Swap

section Hop

variable [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
variable (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E) (F : MpcFamily C)
  (mode : ReshareMode) (sessions : ℕ)

/-- Replacing hidden term seeds and honest pair keys with fresh values changes acceptance in each
game by at most `seedGenHashError` under its query budget. This is the setup privacy step of Goyal
and Song, Theorem 2. The game formulation has no source. -/
def SeedGenResamples : Prop :=
  C.n ≤ 32 → ∀ (D : Coalition C) (X : MpcAux HashSpec F) (A : MpcAdversary HashSpec F E X) (q : ℕ),
      MpcHashBounded mode sessions A q →
        |streamAccepts (baseCache Th)
            (mpcShadowGame (hiddenHash (romHash C aes) D) K F mode D sessions
              A.liftStreams) -
          streamAccepts (baseCache Th)
            (resampledShadowGame (hiddenHash (romHash C aes) D) F mode D sessions K
              A.liftStreams)| ≤ seedGenHashError C q ∧
        |streamAccepts (baseCache Th)
            (mpcEmulatedGame F (hiddenHash (romHash C aes) D) K mode D sessions
              A.liftStreams) -
          streamAccepts (baseCache Th)
            (resampledEmulatedGame (hiddenHash (romHash C aes) D) F mode D sessions K
              A.liftStreams)| ≤ seedGenHashError C q

variable {F} in
variable (C) (E) in
/-- **Privacy of the seed generation.** When the hash budget covers the initial queries, seed
rounds, vote and remaining queries to seed generation cells, replacing the hidden values with
fresh draws changes acceptance by at most `seedGenHashError`. The game formulation has no source.
-/
def SeedPhaseResamples : Prop :=
  ∀ (D : Coalition C) (net : NetAdversary HashSpec C E) (start step tail q : ℕ),
    start + (setupRounds + 1) * step + tail ≤ q →
    IsQueryBoundP net.start (IsNetHash HashSpec) start →
    (∀ state sent, IsQueryBoundP (net.round state sent) (IsNetHash HashSpec) step) →
    ∀ rest : net.State × (C.Party → Option (Tsig.Keys C)) × Bool →
        OracleComp (unifSpec + StreamWorld HashSpec C) Bool,
      (∀ z, IsQueryBoundP (rest z) (WorldCounted (hs := HashSpec) (SeedGenCell C)) tail) →
        |streamAccepts (baseCache Th)
            (seedPhase (hiddenHash (romHash C aes) D) D (liftNet net) >>= rest) -
          streamAccepts (baseCache Th)
            (resampledPhase D (seedPhase (hiddenHash (romHash C aes) D) D (liftNet net)) >>= rest)| ≤
          seedGenHashError C q

-- Keeping the continuations folded avoids evaluating seed samplers during definitional equality checks.

end Hop

/-- Reading the seed from a uniform setup hash answer gives the same distribution as a fresh
dealer seed. -/
theorem derivedSeed_evalDistEq :
    (fun v : HashOutput => Lanes4.read ⟨(digestEquiv v).toArray⟩ 0) <$>
        ($ᵗ HashOutput : ProbComp HashOutput) =ᵈ
      Tsig.lanes4 <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256)) := by
  let e : HashOutput ≃ Lanes4 :=
    digestEquiv.trans EthLib.Cryptography.Hash.Keccak.lanes4BytesEquiv.symm
  have lanes : Tsig.lanes4 = EthLib.Cryptography.Hash.Keccak.lanes4Equiv.symm ∘
      EthLib.Cryptography.Hash.Keccak.lanesBits4Equiv.symm := rfl
  have fresh : Function.Bijective (e.symm ∘ Tsig.lanes4) := by
    rw [lanes]
    exact e.symm.bijective.comp (EthLib.Cryptography.Hash.Keccak.lanesBits4Equiv.symm.trans
      EthLib.Cryptography.Hash.Keccak.lanes4Equiv.symm).bijective
  have law := (SampleableType.map_uniformSample_evalDistEq_of_bijective fresh).map e
  rw [Functor.map_map] at law
  have back : (fun a => e ((e.symm ∘ Tsig.lanes4) a)) = Tsig.lanes4 := by
    funext x
    simp
  rw [back] at law
  exact law.symm

/-- No hash input of a ceremony or of the signing is a cell of the seed generation. -/
theorem seedGenCell_not_sessionOrSigningInput {b : HashInput} (h : SeedGenCell C b) :
    ¬ CeremonyOrSigningInput C b := by
  rcases h with ⟨i, j, reveal, rfl⟩ | ⟨kind, parts, rfl⟩ | ⟨keys, rfl⟩
  · exact seedGenQuery_not_ceremonyOrSigningInput (q := .commit .seedGen i j reveal) rfl
  · exact seedGenQuery_not_ceremonyOrSigningInput (q := .derive .seedGen kind parts) rfl
  · exact seedGenQuery_not_ceremonyOrSigningInput (q := .sharedKeys .seedGen keys) rfl

end ThresholdLeanXmss.Mpc
