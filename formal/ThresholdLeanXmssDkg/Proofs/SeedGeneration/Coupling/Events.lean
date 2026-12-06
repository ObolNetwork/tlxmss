module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.DealerAcceptance

/-!
# Failure events in emulated seed generation

The forgery game records disagreement with the dealer, two openings of a commitment, an early
read of a programmed cell and conflicting writes.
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

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS sampleSeeds samplePairKeys

variable {C : Committee} {E : Type}

section

/-- **Disagreement with the dealer**. An honest operator keeps a different public parameter,
seed for a term held by the coalition, or pair key shared with a corrupt operator. -/
def SetupMisses (D : Coalition C) (pub : TopPublic C) (held : C.Party → Option (Tsig.Keys C)) :
    Prop :=
  ∃ i k, i ∉ D.1 ∧ held i = some k ∧
    (k.publicParam ≠ pub.publicKey.publicParam ∨
      ∃ j ∈ D.1, (∃ T, i ∈ C.holders T ∧ j ∈ C.holders T ∧
          (pub.coalition j).map (·.seed T) ≠ some (k.seed T)) ∨
        (pub.coalition j).map (·.pairKey i) ≠ some (k.pairKey j))

section Game

variable [Field E] [Algebra Bit E]
variable (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E) (circuits : RowCircuits)
  (settings : Settings) (ceremonies : ℕ)

/-- A map after `run'` is a map before it. -/
theorem map_run'_eq {σ α β : Type} {m : Type → Type} [Monad m] [LawfulMonad m] (f : α → β)
    (x : StateT σ m α) (s : σ) : f <$> x.run' s = (f <$> x).run' s := by
  simp only [StateT.run'_eq, StateT.run_map, Functor.map_map]

/-- A map of the result at the end of a computation of the forgery game is a map of its run. -/
theorem run_bind_map_gameM {α β γ : Type} (x : GameM HashSpec C α) (f : α → GameM HashSpec C β)
    (g : β → γ) (st : Tsig.SignerState C) :
    ((x >>= fun a => g <$> f a).run st).run =
      (fun p => ((g p.1.1, p.1.2), p.2)) <$> ((x >>= f).run st).run := by
  simp only [StateT.run_bind, StateT.run_map, WriterT.run_bind, WriterT.run_map, map_bind,
    Functor.map_map]

end Game

end

section

/-- The flags record disagreement with the dealer, ambiguous openings, early reads and
conflicting writes. -/
structure CoupleFlags where
  miss : Bool
  twoOpenings : Bool
  early : Bool
  collide : Bool

variable (C) in
/-- **Two openings**. The log contains distinct reveals with the same commitment header and
digest. -/
def TwoOpenings (log : List (HashInput × HashOutput)) : Prop :=
  ∃ e ∈ log, ∃ e' ∈ log, ∃ (j i : C.Party) (r r' : List Seed),
    decodeCommit .seedGen j i e.1 = some r ∧ decodeCommit .seedGen j i e'.1 = some r' ∧ r ≠ r' ∧
      seedOfOutput e.2 = seedOfOutput e'.2

/-- The parameter cell, term cells and pair cells that `programKeys` writes, each with its
value. -/
def programCells (D : Coalition C) (publicParam : PublicParam)
    (corrupt : C.Party → Option (Tsig.Keys C)) (high : Seed) (view : C.Party → C.Party → Parts C) :
    List (HashInput × Seed) :=
  let firstHonest := fun (S : Finset C.Party) => (C.parties.find? fun i => i ∈ S ∧ i ∉ D.1).getD
    (firstParty C)
  (deriveBytes .seedGen .parameter
      (C.parties.map fun j => (view (firstHonest Finset.univ) j).parameter),
    ⟨publicParam.lo, publicParam.hi, high.w2, high.w3⟩) ::
  ((C.terms.filterMap fun T => (C.parties.find? fun j => j ∈ D.1 ∧ j ∈ C.holders T).map fun j =>
      (deriveBytes .seedGen .term ((C.parties.filter (· ∈ C.holders T)).map fun k =>
        (view (firstHonest (C.holders T)) k).term T), ((corrupt j).map (·.seed T)).getD zeroSeed)) ++
    C.parties.flatMap fun j => C.parties.filterMap fun i =>
      if h : j ∈ D.1 ∧ i ∉ D.1 then
        some (deriveBytes .seedGen .pair
          [(view i (C.pairOf i j (fun e => h.2 (e ▸ h.1))).1.1).pair
              (C.pairOf i j (fun e => h.2 (e ▸ h.1))).1.2,
            (view i (C.pairOf i j (fun e => h.2 (e ▸ h.1))).1.2).pair
              (C.pairOf i j (fun e => h.2 (e ▸ h.1))).1.1],
          ((corrupt j).map (·.pairKey i)).getD zeroSeed)
      else none)

/-- **Early cell**. An input already has a value when the simulator programs it. -/
def EarlyCell (s : TableState C) (cells : List (HashInput × Seed)) : Prop :=
  ∃ c ∈ cells, (s.table c.1).isSome

/-- **Conflicting writes**. Two programmed entries have the same input and different values. -/
def CellsCollide (cells : List (HashInput × Seed)) : Prop :=
  ∃ c ∈ cells, ∃ c' ∈ cells, c.1 = c'.1 ∧ c.2 ≠ c'.2

section Emulation

variable (aes : Aes) (D : Coalition C)

/-- Seed generation records early and conflicting writes at programming and tests the final log
for two openings. -/
def seedGenEmulationFlags (publicParam : PublicParam) (corrupt : C.Party → Option (Tsig.Keys C))
    (A : NetAdversary (StreamWorld HashSpec C) C E) (state : A.State) :
    SetupM C (A.State × (C.Party → Option (Tsig.Keys C)) × Bool × Bool × Bool) := do
  let parts ← (byteWorld (C := C) aes).roles.honest
    (liftComp (OverPermutation.sequenceFin fun (_ : C.Party) => (sampleParts : ProbComp (Parts C))) _)
  let steps ← startSteps (byteWorld (C := C) aes).roles D fun i =>
    (seedGenWith ((byteWorld (C := C) aes).emulatedHash D) i (parts i) :
      PartyM (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C))
  let (state, steps, sent) ← stepRound (byteWorld (C := C) aes).roles D A state steps
  let s ← get
  let view := fun (i j : C.Party) =>
    if j ∈ D.1 then readReveal .seedGen ((byteWorld (C := C) aes).extract s .seedGen
      (Msg.hashesOf (sent j i)) j i) i j else parts j
  let high ← (byteWorld (C := C) aes).roles.honest (liftM ($ᵗ BitVec 256 : ProbComp _))
  let cells := programCells D publicParam corrupt (Tsig.lanes4 high) view
  modify (programKeys (byteWorld (C := C) aes) D publicParam corrupt (Tsig.lanes4 high) view)
  let (state, keys) ← executeRounds (byteWorld (C := C) aes).roles D A (setupRounds - 1) state steps
  let s' ← get
  pure (state, keys, decide (TwoOpenings C s'.log), decide (EarlyCell s cells),
    decide (CellsCollide cells))

/-- Discarding the failure flags recovers the emulated seed generation. -/
theorem seedGenEmulationFlags_map (publicParam : PublicParam)
    (corrupt : C.Party → Option (Tsig.Keys C)) (A : NetAdversary (StreamWorld HashSpec C) C E)
    (state : A.State) :
    (fun r => (r.1, r.2.1)) <$> seedGenEmulationFlags aes D publicParam corrupt A state =
      seedGenEmulation (byteWorld aes) D publicParam corrupt A state := by
  unfold seedGenEmulationFlags seedGenEmulation
  simp only [map_bind, map_pure]
  refine bind_congr fun parts => bind_congr fun steps => bind_congr fun r => bind_congr fun s =>
    bind_congr fun high => bind_congr fun _ => ?_
  conv_rhs => rw [← bind_pure (executeRounds _ _ _ _ _ _)]
  exact bind_congr fun r' => StateT.ext fun s => by simp

/-- `forgerSetupTop` of the world on bytes with the flags of `seedGenEmulationFlags`. -/
def forgerSetupTopFlags (A : NetAdversary (StreamWorld HashSpec C) C E) (pub : TopPublic C)
    (bottom : Fin (2 ^ LAYER_HEIGHT) → Option (Tsig.BottomTree × Digest)) :
    SetupM C ((Dealt C × (C.Term → Seed) × (C.Party → Option (Tsig.Keys C)) ×
      CeremonyState C A.State Unit) × Bool × Bool × Bool) := do
  let data : Dealt C := ⟨pub.coalition, bottom, pub.top, fun _ => ⟨0, 0⟩⟩
  let state ← (byteWorld (C := C) aes).roles.adversary A.start
  let (state, keys, flags) ← seedGenEmulationFlags aes D pub.publicKey.publicParam pub.coalition A
    state
  let (state, ok) ← voteRound (byteWorld (C := C) aes).roles D A state fun i =>
    (keys i).map fun _ => ((byteWorld (C := C) aes).emulatedHash D).voteSeed pub.publicKey.publicParam
  let held := committed ok keys
  pure ((data, gameSeeds D held, held, ceremonySeedState D state keys ok ()), flags)

end Emulation

section Game

variable [Field E] [Algebra Bit E]
variable (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E) (circuits : RowCircuits)
  (settings : Settings) (ceremonies : ℕ)

/-- Mapping a setup result commutes with lifting it into the game. -/
theorem liftTable_liftSetup_map {α β : Type} (f : α → β) (x : SetupM C α) :
    liftTable (liftSetup (f <$> x)) = f <$> liftTable (liftSetup x) :=
  StateT.ext fun s => by
    simp only [liftTable, liftSetup, StateT.run_mk, StateT.run_map, simulateQ_map]

/-- The main of `dkgReductionTop` with the four flags of its emulated setup as a second output. -/
def dkgReductionTopFlagsMain (D : Coalition C) (A : DkgForger HashSpec C E) (pub : TopPublic C) :
    OracleComp (TopForgerSpec C) (Tsig.Forgery × CoupleFlags) := (do
  let bottom ← liftTable (treePhase (C := C))
  let ((data, seeds, keys, s), twoOpenings, early, collide) ←
    liftTable (liftSetup (forgerSetupTopFlags aes D (liftNet A.net) pub bottom))
  let forgery ← (simulateQ (forgerTopImpl (byteWorld aes) D K circuits settings ceremonies data seeds
    keys A) A.main).run' s
  pure (forgery, CoupleFlags.mk (decide (SetupMisses D pub keys)) twoOpenings early collide)).run'
    ⟨∅, ∅, ∅, [], []⟩

/-- **Forgery game with setup flags**. The output includes the forgery test and the flags from
the emulated setup of `dkgReductionTop`. -/
def topForgeryGameFlags (D : Coalition C) (A : DkgForger HashSpec C E) :
    OracleComp (unifSpec + HashSpec) (Bool × CoupleFlags) := do
  let (out, st) ← (Tsig.scheme C (Tsig.romHash C)).keyGen
  let top ← dealerTree (Tsig.romHash C) st.dealer.publicParam st.dealer.seeds .top
  let topOperators : QueryImpl (TopSessionSpec C) (GameM HashSpec C) := fun request =>
    StateT.mk fun st => liftM (topAnswer (Tsig.romHash C) D top st request)
  let run : GameM HashSpec C (Tsig.Forgery × CoupleFlags) := do
    let coalition ← corruptCoalition (Tsig.romHash C) D
    simulateQ (QueryImpl.ofLift (unifSpec + HashSpec) (GameM HashSpec C) +
        (staticOperators (Tsig.romHash C) + topOperators))
      (dkgReductionTopFlagsMain aes K circuits settings ceremonies D A
        ⟨out.publicKey, top, coalition⟩)
  let ((result, _), log) ← (run.run st).run
  let accepted ← Tsig.checkForgery (Tsig.scheme C (Tsig.romHash C)) out st (result.1, log)
  pure (accepted, result.2)

/-- A Boolean map of a game is below the sum of two maps that cover it. -/
theorem accepts_map_le_add {α : Type} (cache : HashSpec.QueryCache)
    (game : OracleComp (unifSpec + HashSpec) α) (f g h : α → Bool)
    (cover : ∀ z, f z = true → g z = true ∨ h z = true) :
    accepts cache (f <$> game) ≤ accepts cache (g <$> game) + accepts cache (h <$> game) := by
  have key : ∀ k : α → Bool, accepts cache (k <$> game) =
      (Pr{let z ← (simulateQ HashSpec.romImpl game).run' cache}[k z = true]).toReal := by
    intro k
    change (Pr{let b ← (simulateQ HashSpec.romImpl (k <$> game)).run' cache}[b = true]).toReal = _
    rw [simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map, prEvent_map,
      StateT.run'_eq, prEvent_map]
  rw [key f, key g, key h, ← ENNReal.toReal_add (ne_top_of_le_ne_top one_ne_top (prEvent_le_one _))
    (ne_top_of_le_ne_top one_ne_top (prEvent_le_one _))]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top one_ne_top (prEvent_le_one _),
    ne_top_of_le_ne_top one_ne_top (prEvent_le_one _)⟩) ?_
  exact (prEvent_mono _ _ _ fun z hz => cover z hz).trans (prEvent_or_le _ _ _)

/-- **Two-opening bound**. The birthday bound on pairs of logged queries limits the probability
of a commitment with distinct openings. -/
def TwoOpeningsRare : Prop :=
  ∀ (D : Coalition C) (A : DkgForger HashSpec C E) (q : ℕ),
    DkgForgerHashBounded circuits settings ceremonies A q →
      accepts (baseCache Th)
          ((fun z => z.2.twoOpenings) <$> topForgeryGameFlags aes K circuits settings ceremonies D A) ≤
        coupleExtractError q

/-- **Early-cell bound** on the probability that a designated input already holds a value at
programming. -/
def EarlyCellRare : Prop :=
  ∀ (D : Coalition C) (A : DkgForger HashSpec C E) (q : ℕ),
    DkgForgerHashBounded circuits settings ceremonies A q →
      accepts (baseCache Th)
          ((fun z => z.2.early) <$> topForgeryGameFlags aes K circuits settings ceremonies D A) ≤
        coupleEarlyError D q

/-- **Conflicting-write bound** on the probability that programming assigns different values to
one input. -/
def CellsCollideRare : Prop :=
  ∀ (D : Coalition C) (A : DkgForger HashSpec C E) (q : ℕ),
    DkgForgerHashBounded circuits settings ceremonies A q →
      accepts (baseCache Th)
          ((fun z => z.2.collide) <$> topForgeryGameFlags aes K circuits settings ceremonies D A) ≤
        coupleCollideError D q

end Game

end

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing
