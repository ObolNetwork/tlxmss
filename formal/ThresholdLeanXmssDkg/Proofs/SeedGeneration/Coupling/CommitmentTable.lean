module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.RareEarly

/-!
# The coalition's view when the simulator programs the table

The prefix ends after the commit round. Logged calls at honest commitments bound how much this
view can reveal about the fresh parts.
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

section Prefix

variable (aes : Aes) (D : Coalition C)

/-- **The prefix of the emulated setup**. The start of the adversary, the fresh parts, the
first steps of the honest operators, the commit round and the table at the programming. -/
def setupPrefix (A : NetAdversary (StreamWorld HashSpec C) C E) :
    SetupM C ((C.Party → Parts C) × (A.State ×
      (C.Party → Step (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C)) ×
      (C.Party → C.Party → Option (Msg E))) × TableState C) := do
  let state ← (byteWorld (C := C) aes).roles.adversary A.start
  let parts ← (byteWorld (C := C) aes).roles.honest
    (liftComp (OverPermutation.sequenceFin fun (_ : C.Party) => (sampleParts : ProbComp (Parts C))) _)
  let steps ← startSteps (byteWorld (C := C) aes).roles D fun i =>
    (seedGenWith ((byteWorld (C := C) aes).emulatedHash D) i (parts i) :
      PartyM (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C))
  let r ← stepRound (byteWorld (C := C) aes).roles D A state steps
  let s ← get
  pure (parts, r, s)

/-- The corrupt entries of the views of the programming, from the log and the messages of the
commit round, as `seedGenEmulation` reads them. -/
def logView (log : List (HashInput × HashOutput)) (sent : C.Party → C.Party → Option (Msg E))
    (i j : C.Party) : Parts C :=
  readReveal .seedGen (extractReveal ⟨∅, ∅, ∅, log, []⟩ .seedGen (Msg.hashesOf (sent j i)) j i) i j

end Prefix

section Rest

variable (aes : Aes) (D : Coalition C)

/-- The rest of `forgerSetupTopSplit` after `setupPrefix`. -/
private def setupRest (A : NetAdversary (StreamWorld HashSpec C) C E) (pub : TopPublic C)
    (bottom : Fin (2 ^ LAYER_HEIGHT) → Option (Tsig.BottomTree × Digest))
    (z : (C.Party → Parts C) × (A.State ×
      (C.Party → Step (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C)) ×
      (C.Party → C.Party → Option (Msg E))) × TableState C) :
    SetupM C ((Dealt C × (C.Term → Seed) × (C.Party → Option (Tsig.Keys C)) ×
      CeremonyState C A.State Unit) × Bool × Bool × Bool × Bool × Bool) :=
  match z with
  | (parts, (state, steps, sent), s) => do
    let data : Dealt C := ⟨pub.coalition, bottom, pub.top, fun _ => ⟨0, 0⟩⟩
    let r ← (do
      let view := fun (i j : C.Party) =>
        if j ∈ D.1 then readReveal .seedGen ((byteWorld (C := C) aes).extract s .seedGen
          (Msg.hashesOf (sent j i)) j i) i j else parts j
      let high ← (byteWorld (C := C) aes).roles.honest (liftM ($ᵗ BitVec 256 : ProbComp _))
      let cells := programCells D pub.publicKey.publicParam pub.coalition (Tsig.lanes4 high) view
      modify (programKeys (byteWorld (C := C) aes) D pub.publicKey.publicParam pub.coalition
        (Tsig.lanes4 high) view)
      let (state, keys) ← executeRounds (byteWorld (C := C) aes).roles D A (setupRounds - 1) state
        steps
      let s' ← get
      pure (state, keys, decide (TwoOpenings C s'.log), decide (EarlyCell s cells),
        decide (CellsCollide cells), decide (CollideHonest D parts),
        decide (CollideGuess D parts view)) : SetupM C _)
    match r with
    | (state, keys, flags) => do
      let (state, ok) ← voteRound (byteWorld (C := C) aes).roles D A state fun i =>
        (keys i).map fun _ =>
          ((byteWorld (C := C) aes).emulatedHash D).voteSeed pub.publicKey.publicParam
      let held := committed ok keys
      pure ((data, gameSeeds D held, held, ceremonySeedState D state keys ok ()), flags)

private theorem forgerSetupTopSplit_eq_prefix (A : NetAdversary (StreamWorld HashSpec C) C E)
    (pub : TopPublic C) (bottom : Fin (2 ^ LAYER_HEIGHT) → Option (Tsig.BottomTree × Digest)) :
    forgerSetupTopSplit aes D A pub bottom =
      setupPrefix aes D A >>= setupRest aes D A pub bottom := by
  unfold forgerSetupTopSplit seedGenEmulationSplit setupPrefix setupRest
  simp only [bind_assoc, pure_bind]

end Rest

/-- A flag of a computation that is an event of the output of a prefix, whatever the rest does, has
the probability of that event on the prefix. -/
private theorem prEvent_flag_eq_prefix {β γ : Type} (m : SetupM C γ) (F : γ → Bool) (pre : SetupM C β)
    (R : β → SetupM C γ) (Q : β → Prop) (hm : m = pre >>= R)
    (hR : ∀ z, F <$> R z = (fun _ => decide (Q z)) <$> R z)
    (init : TableState C) (cache : HashSpec.QueryCache) :
    Pr{let b ← (simulateQ HashSpec.romImpl ((F <$> m).run' init)).run' cache}[b = true] =
      Pr{let z ← (simulateQ HashSpec.romImpl (pre.run' init)).run' cache}[Q z] := by
  have hrun : (F <$> m).run' init = pre.run init >>= fun x =>
      (R x.1).run x.2 >>= fun _ => pure (decide (Q x.1)) := by
    rw [hm]
    simp only [map_bind, hR]
    simp only [StateT.run'_eq, StateT.run_bind, map_eq_bind_pure_comp, Function.comp_def,
      bind_assoc, StateT.run_pure, pure_bind]
  rw [hrun, prEvent_run'_discard]
  simp only [simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map]
  exact prEvent_congr_of_support _ _ _ fun z _ => by simp

/-- `CollideGuess` reads a view only at corrupt places. -/
private theorem collideGuess_mixView (D : Coalition C) (parts : C.Party → Parts C)
    (view : C.Party → C.Party → Parts C) :
    CollideGuess D parts (mixView D view parts) ↔ CollideGuess D parts view := by
  unfold CollideGuess mixView
  constructor
  · rintro (⟨T, T', hT, m, hm, m', hm', h1, h2, h3, h4, e1, e2⟩ |
      ⟨j, i, j', i', hj, hi, hj', hi', hne, e1, e2⟩)
    · simp only [h2, ↓reduceIte] at e1
      simp only [h4, ↓reduceIte] at e2
      exact .inl ⟨T, T', hT, m, hm, m', hm', h1, h2, h3, h4, e1, e2⟩
    · simp only [hj', ↓reduceIte] at e1
      simp only [hj, ↓reduceIte] at e2
      exact .inr ⟨j, i, j', i', hj, hi, hj', hi', hne, e1, e2⟩
  · rintro (⟨T, T', hT, m, hm, m', hm', h1, h2, h3, h4, e1, e2⟩ |
      ⟨j, i, j', i', hj, hi, hj', hi', hne, e1, e2⟩)
    · refine .inl ⟨T, T', hT, m, hm, m', hm', h1, h2, h3, h4, ?_, ?_⟩
      · simp only [h2, ↓reduceIte]; exact e1
      · simp only [h4, ↓reduceIte]; exact e2
    · refine .inr ⟨j, i, j', i', hj, hi, hj', hi', hne, ?_, ?_⟩
      · simp only [hj', ↓reduceIte]; exact e1
      · simp only [hj, ↓reduceIte]; exact e2

/-- The inputs of the programmed cells do not read the values. -/
private theorem programCells_map_fst (D : Coalition C) (publicParam publicParam' : PublicParam)
    (corrupt corrupt' : C.Party → Option (Tsig.Keys C)) (high high' : Seed)
    (view : C.Party → C.Party → Parts C) :
    (programCells D publicParam corrupt high view).map Prod.fst =
      (programCells D publicParam' corrupt' high' view).map Prod.fst := by
  simp only [programCells, List.map_cons, List.map_append, List.map_filterMap, List.map_flatMap,
    Option.map_map, Function.comp_def, apply_dite (Option.map Prod.fst), Option.map_some,
    Option.map_none]

private theorem earlyCell_programCells_iff (D : Coalition C) (s : TableState C)
    (publicParam publicParam' : PublicParam) (corrupt corrupt' : C.Party → Option (Tsig.Keys C))
    (high high' : Seed) (view : C.Party → C.Party → Parts C) :
    EarlyCell s (programCells D publicParam corrupt high view) ↔
      EarlyCell s (programCells D publicParam' corrupt' high' view) := by
  have e := programCells_map_fst D publicParam publicParam' corrupt corrupt' high high' view
  have key : ∀ L : List (HashInput × Seed), EarlyCell s L ↔ ∃ x ∈ L.map Prod.fst,
      (s.table x).isSome := fun L => by simp [EarlyCell]
  rw [key, key, e]

section Flags

variable (aes : Aes)

/-- The event of `CollideGuessRunHit` is `CollideGuess` on the output of `setupPrefix`, with the
views of the log and of the messages. -/
theorem prEvent_collideGuess_eq_prefix (D : Coalition C) (A : DkgForger HashSpec C E)
    (pub : TopPublic C) (bottom : Fin (2 ^ LAYER_HEIGHT) → Option (Tsig.BottomTree × Digest))
    (cache : HashSpec.QueryCache) :
    Pr{let b ← (simulateQ HashSpec.romImpl
      ((fun f => f.2.2.2.2) <$> setupSplitRun aes D A pub bottom)).run' cache}[b = true] =
      Pr{let z ← (simulateQ HashSpec.romImpl
        ((setupPrefix aes D (liftNet A.net)).run' ⟨∅, ∅, ∅, [], []⟩)).run' cache}[
        CollideGuess D z.1 (logView z.2.2.log z.2.1.2.2)] := by
  have e : (fun f => f.2.2.2.2) <$> setupSplitRun aes D A pub bottom =
      ((fun r => r.2.2.2.2.2) <$> forgerSetupTopSplit aes D (liftNet A.net) pub bottom).run'
        ⟨∅, ∅, ∅, [], []⟩ := by
    unfold setupSplitRun
    simp only [StateT.run'_eq, StateT.run_map, Functor.map_map]
  rw [e]
  refine prEvent_flag_eq_prefix _ _ _ _ _ (forgerSetupTopSplit_eq_prefix aes D _ pub bottom)
    (fun z => ?_) _ _
  rcases z with ⟨parts, ⟨state, steps, sent⟩, s⟩
  have h : CollideGuess D parts (fun i j => if j ∈ D.1 then readReveal .seedGen
      ((byteWorld (C := C) aes).extract s .seedGen (Msg.hashesOf (sent j i)) j i) i j
      else parts j) ↔ CollideGuess D parts (logView s.log sent) :=
    collideGuess_mixView D parts (logView s.log sent)
  simp only [setupRest, map_bind, bind_assoc, pure_bind, map_pure, h]

/-- The event of `EarlyCellRunRare` is an early programmed cell on the output of `setupPrefix`,
with the views of the log and of the messages. -/
theorem prEvent_early_eq_prefix (D : Coalition C) (A : DkgForger HashSpec C E)
    (pub : TopPublic C) (bottom : Fin (2 ^ LAYER_HEIGHT) → Option (Tsig.BottomTree × Digest))
    (cache : HashSpec.QueryCache) :
    Pr{let b ← (simulateQ HashSpec.romImpl
      ((fun fl => fl.early) <$> setupFlagsRun aes D A pub bottom)).run' cache}[b = true] =
      Pr{let z ← (simulateQ HashSpec.romImpl
        ((setupPrefix aes D (liftNet A.net)).run' ⟨∅, ∅, ∅, [], []⟩)).run' cache}[
        EarlyCell z.2.2 (programCells D pub.publicKey.publicParam pub.coalition zeroSeed
          (mixView D (logView z.2.2.log z.2.1.2.2) z.1))] := by
  have e : (fun fl => fl.early) <$> setupFlagsRun aes D A pub bottom =
      ((fun r => r.2.2.1) <$> forgerSetupTopSplit aes D (liftNet A.net) pub bottom).run'
        ⟨∅, ∅, ∅, [], []⟩ := by
    unfold setupFlagsRun
    rw [← forgerSetupTopSplit_map]
    simp only [StateT.run'_eq, StateT.run_map, Functor.map_map]
    rfl
  rw [e]
  refine prEvent_flag_eq_prefix _ _ _ _ _ (forgerSetupTopSplit_eq_prefix aes D _ pub bottom)
    (fun z => ?_) _ _
  rcases z with ⟨parts, ⟨state, steps, sent⟩, s⟩
  have h : ∀ high, EarlyCell s (programCells D pub.publicKey.publicParam pub.coalition high
      (fun i j => if j ∈ D.1 then readReveal .seedGen
        ((byteWorld (C := C) aes).extract s .seedGen (Msg.hashesOf (sent j i)) j i) i j
        else parts j)) ↔ EarlyCell s (programCells D pub.publicKey.publicParam pub.coalition
          zeroSeed (mixView D (logView s.log sent) parts)) := fun high =>
    earlyCell_programCells_iff D s _ _ _ _ high zeroSeed (mixView D (logView s.log sent) parts)
  simp only [setupRest, map_bind, bind_assoc, pure_bind, map_pure, h]

end Flags

section Hidden

/-- **Honest commitment input** for a receiver. The honest sender uses the reveal from its
sampled parts. -/
def HonestCommit (D : Coalition C) (parts : C.Party → Parts C) (x : HashInput) : Prop :=
  ∃ i j : C.Party, i ∉ D.1 ∧ x = commitBytes .seedGen i j (revealTo .seedGen (parts i) i j)

/-- **Commitment hit** in the query log at an honest commitment input. -/
def CommitHit (D : Coalition C) (parts : C.Party → Parts C)
    (log : List (HashInput × HashOutput)) : Prop :=
  ∃ e ∈ log, HonestCommit D parts e.1

variable (aes : Aes) (circuits : RowCircuits) (settings : Settings) (ceremonies : ℕ)

/-- **Hiding of honest parts at programming**. For a forger within its query budget, an
independent draw of the parts bounds each event of the parts, log and messages up to a hit
on an honest commitment. The comparison uses VCV-io's hidden-seed lemma. -/
def SetupViewsHidden : Prop :=
  ∀ (D : Coalition C) (A : DkgForger HashSpec C E) (q : ℕ),
    DkgForgerHashBounded circuits settings ceremonies A q → ∀ cache : HashSpec.QueryCache,
      ∃ μ : ProbComp (List (HashInput × HashOutput) × (C.Party → C.Party → Option (Msg E))),
        (∀ y ∈ support μ, y.1.length ≤ q) ∧
        ∀ P : (C.Party → Parts C) → List (HashInput × HashOutput) →
            (C.Party → C.Party → Option (Msg E)) → Prop,
          Pr{let z ← (simulateQ HashSpec.romImpl
              ((setupPrefix aes D (liftNet A.net)).run' ⟨∅, ∅, ∅, [], []⟩)).run' cache}[
              P z.1 z.2.2.log z.2.1.2.2] ≤
            Pr{let y ← μ; let own ← allParts (C := C)}[
              P own y.1 y.2 ∨ CommitHit D own y.1]

end Hidden

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing
