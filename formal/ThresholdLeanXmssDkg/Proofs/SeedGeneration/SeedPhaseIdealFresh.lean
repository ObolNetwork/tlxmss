module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.SeedPhaseIdealBound
public import ThresholdLeanXmssDkg.Proofs.Mpc.Law

/-!
# Fresh hidden values in the ideal seed phase

Comparing echo inputs isolates the term values and pair keys in the held output. The probability
of an echo mismatch bounds the cost of resampling them for a bounded network adversary.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.SeedGeneration

open ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

variable {C : Committee} {E : Type} (aes : Aes) (Th : HashInput → HashOutput)

section MapParty

variable {ι : Type} {hs : OracleSpec ι} {α β : Type}

/-- A round of steps with outputs under a map of each operator. -/
private theorem stepRound_mapParty (D : Coalition C) (A : NetAdversary hs C E) (f : C.Party → α → β)
    (state : A.State) (steps : C.Party → Step hs C E RealSpec α) :
    stepRound publicRoles D A state (fun i => ThresholdLeanXmss.Dkg.Step.map (f i) (steps i)) =
      (fun r => (r.1, (fun i => ThresholdLeanXmss.Dkg.Step.map (f i) (r.2.1 i)), r.2.2)) <$>
        stepRound publicRoles D A state steps := by
  unfold stepRound
  simp only [ThresholdLeanXmss.Dkg.Step.outbox_map, ThresholdLeanXmss.Dkg.Step.delivered_map,
    map_bind, map_pure]
  refine bind_congr fun r => ?_
  rw [show ∀ X : OracleComp (unifSpec + hs) (C.Party → Step hs C E RealSpec α),
      (X >>= fun a => pure (r.1, (fun i => ThresholdLeanXmss.Dkg.Step.map (f i) (a i)), r.2)) =
        (X >>= fun a => pure fun i => ThresholdLeanXmss.Dkg.Step.map (f i) (a i)) >>=
          fun b => pure (r.1, b, r.2) from fun X => by simp only [bind_assoc, pure_bind],
    ← ThresholdLeanXmss.Dkg.sequenceFin_bind_pure]
  congr 2
  funext j
  cases steps j with
  | done out => simp [ThresholdLeanXmss.Dkg.Step.map]
  | wait outbox resume =>
    simp only [ThresholdLeanXmss.Dkg.Step.map]
    split_ifs
    · simp
    · rw [ThresholdLeanXmss.Dkg.advance_map, map_eq_bind_pure_comp]
      rfl
  | call input resume => simp [ThresholdLeanXmss.Dkg.Step.map]

/-- The rounds of steps with outputs under a map of each operator. -/
private theorem executeRounds_mapParty (D : Coalition C) (A : NetAdversary hs C E) (f : C.Party → α → β) :
    ∀ (fuel : ℕ) (state : A.State) (steps : C.Party → Step hs C E RealSpec α),
    executeRounds publicRoles D A fuel state
        (fun i => ThresholdLeanXmss.Dkg.Step.map (f i) (steps i)) =
      (fun r => (r.1, fun i => (r.2 i).map (f i))) <$> executeRounds publicRoles D A fuel state steps
  | 0, state, steps => by simp [executeRounds, ThresholdLeanXmss.Dkg.Step.output_map]
  | fuel + 1, state, steps => by
    have hd : (∀ i, i ∉ D.1 → (ThresholdLeanXmss.Dkg.Step.map (f i) (steps i)).isDone) ↔
        ∀ i, i ∉ D.1 → (steps i).isDone := by
      simp only [ThresholdLeanXmss.Dkg.Step.isDone_map]
    simp only [executeRounds]
    split_ifs with h1 h2 h2
    · simp [ThresholdLeanXmss.Dkg.Step.output_map]
    · exact absurd (hd.1 h1) h2
    · exact absurd (hd.2 h2) h1
    · rw [stepRound_mapParty, map_bind, bind_map_left]
      exact bind_congr fun r => executeRounds_mapParty D A f fuel r.1 r.2.1

/-- **A phase with outputs under a map of each operator** is the phase with its outputs mapped. -/
private theorem executePhase_mapParty (D : Coalition C) (A : NetAdversary hs C E) (fuel : ℕ)
    (state : A.State) (f : C.Party → α → β) (program : C.Party → PartyM hs C E RealSpec α) :
    executePhase publicRoles D A fuel state (fun i => f i <$> program i) =
      (fun r => (r.1, fun i => (r.2 i).map (f i))) <$>
        executePhase publicRoles D A fuel state program := by
  unfold executePhase startSteps
  have h : ∀ i : C.Party, (if i ∈ D.1 then pure (Step.done none) else
      (publicRoles (hs := hs)).honest (advance (f i <$> program i).run) :
        OracleComp (unifSpec + hs) (Step hs C E RealSpec β)) =
      ((if i ∈ D.1 then pure (Step.done none) else (publicRoles (hs := hs)).honest
        (advance (program i).run)) >>= fun s => pure (ThresholdLeanXmss.Dkg.Step.map (f i) s)) := by
    intro i
    split_ifs
    · simp [ThresholdLeanXmss.Dkg.Step.map]
    · rw [OptionT.run_map, ThresholdLeanXmss.Dkg.advance_map, map_eq_bind_pure_comp]
      rfl
  simp only [h]
  rw [ThresholdLeanXmss.Dkg.sequenceFin_bind_pure, bind_assoc, map_bind]
  simp only [pure_bind]
  exact bind_congr fun steps => executeRounds_mapParty D A f fuel state steps

end MapParty

attribute [local instance] Classical.propDecidable

section Overwrite

variable {γ δ : Type}

/-- The list `r` with the value `d` at each position of `l` where `v` gives `some d`. -/
private def overwriteList (v : γ → Option δ) (z : δ) : List γ → List δ → List δ
  | [], r => r
  | x :: l, r => (v x).getD (r.headD z) :: overwriteList v z l r.tail

private theorem getD_overwriteList (v : γ → Option δ) (z : δ) :
    ∀ (l : List γ) (r : List δ) (k : ℕ) (hk : k < l.length),
      (overwriteList v z l r).getD k z = (v l[k]).getD (r.getD k z)
  | [], _, _, hk => absurd hk (Nat.not_lt_zero _)
  | x :: l, r, 0, _ => by cases r <;> simp [overwriteList]
  | x :: l, r, k + 1, hk => by
    simp only [overwriteList, List.getD_cons_succ, List.getElem_cons_succ]
    rw [getD_overwriteList v z l r.tail k (by simpa using hk)]
    cases r <;> simp

/-- A `mapM` whose function gives `pure d` at each position where `v` gives `some d` is the
`mapM` of a second such function with these values written over. -/
private theorem mapM_eq_overwriteList {m : Type → Type} [Monad m] [LawfulMonad m] (v : γ → Option δ)
    (z : δ) (g g' : γ → m δ) : ∀ l : List γ,
    (∀ x ∈ l, ∀ d, v x = some d → g x = pure d) → (∀ x ∈ l, v x = none → g x = g' x) →
    (∀ x ∈ l, ∀ d, v x = some d → ∃ d', g' x = pure d') →
    l.mapM g = overwriteList v z l <$> l.mapM g'
  | [], _, _, _ => by simp [overwriteList]
  | x :: l, hv, hn, hs => by
    have ih := mapM_eq_overwriteList v z g g' l (fun y hy => hv y (.tail _ hy))
      (fun y hy => hn y (.tail _ hy)) (fun y hy => hs y (.tail _ hy))
    rw [List.mapM_cons, List.mapM_cons, ih]
    cases hx : v x with
    | none =>
      rw [hn x (.head _) hx]
      simp [overwriteList, hx, map_bind]
    | some d =>
      obtain ⟨d', hd'⟩ := hs x (.head _) d hx
      rw [hv x (.head _) d hx, hd']
      simp [overwriteList, hx]

end Overwrite

section Structure

variable {ι : Type} {hs : OracleSpec ι}

/-- The derived keys of operator `i` with the seed `term T` at each held term that the coalition
lacks and the key `pair` at each pair with an honest operator. -/
private def fixKeys (D : Coalition C) (i : C.Party) (term : C.Term → Seed) (pair : C.Pair → Seed)
    (k : Seed × (C.Term → Seed) × (C.Party → Seed)) : Seed × (C.Term → Seed) × (C.Party → Seed) :=
  (k.1, fun T => if i ∈ C.holders T ∧ ¬ KnownTo D.1 T then term T else k.2.1 T,
    fun j => if h : j = i then k.2.2 j else if j ∈ D.1 then k.2.2 j else
      pair (C.pairOf i j (Ne.symm h)))

/-- The derived keys use the private term and pair values at their hidden entries. -/
private theorem deriveKeysIdeal_eq_fixKeys (hash : Hash C (OracleComp (unifSpec + hs))) (D : Coalition C)
    (c : C.Party → C.Party → Seed) (t t₀ : C.Term → Seed) (pr pr₀ : C.Pair → Seed) (i : C.Party)
    (view : C.Party → Parts C) :
    deriveKeysIdeal hash D ⟨c, t, pr⟩ i view =
      fixKeys D i t pr <$> deriveKeysIdeal hash D ⟨c, t₀, pr₀⟩ i view := by
  unfold deriveKeysIdeal
  rw [mapM_eq_overwriteList (fun T => if i ∈ C.holders T ∧ ¬ KnownTo D.1 T then some (t T) else none)
      zeroSeed _ (fun T => if i ∈ C.holders T then
        (if KnownTo D.1 T then hash.derive .seedGen .term
          ((C.parties.filter (· ∈ C.holders T)).map fun j => (view j).term T) else pure (t₀ T))
        else pure zeroSeed) C.terms (fun T _ d hd => by
        split_ifs at hd with hc
        · cases hd
          simp [hc.1, hc.2]) (fun T _ hd => by
        split_ifs at hd with hc
        · have : i ∉ C.holders T ∨ KnownTo D.1 T := by tauto
          rcases this with h | h
          · simp [h]
          · simp [h]) (fun T _ d hd => by
        split_ifs at hd with hc
        · exact ⟨t₀ T, by simp [hc.1, hc.2]⟩),
    mapM_eq_overwriteList (fun j => if h : j = i then none else if j ∈ D.1 then none else
        some (pr (C.pairOf i j (Ne.symm h)))) zeroSeed _ (fun j => if h : j = i then pure zeroSeed
        else (if j ∈ D.1 then hash.derive .seedGen .pair
          [(view (C.pairOf i j (Ne.symm h)).1.1).pair (C.pairOf i j (Ne.symm h)).1.2,
            (view (C.pairOf i j (Ne.symm h)).1.2).pair (C.pairOf i j (Ne.symm h)).1.1]
        else pure (pr₀ (C.pairOf i j (Ne.symm h))))) C.parties (fun j _ d hd => by
        split_ifs at hd with h1 h2
        · cases hd
          simp [h1, h2]) (fun j _ hd => by
        split_ifs at hd with h1 h2
        · simp [h1]
        · simp [h1, h2]) (fun j _ d hd => by
        split_ifs at hd with h1 h2
        · exact ⟨pr₀ (C.pairOf i j (Ne.symm h1)), by simp [h1, h2]⟩)]
  simp only [map_bind, bind_map_left, map_pure]
  refine bind_congr fun param => bind_congr fun term => bind_congr fun pair => ?_
  have hT : ∀ T : C.Term, (overwriteList (fun T => if i ∈ C.holders T ∧ ¬ KnownTo D.1 T then
      some (t T) else none) zeroSeed C.terms term).getD (C.terms.idxOf T) zeroSeed =
      if i ∈ C.holders T ∧ ¬ KnownTo D.1 T then t T else term.getD (C.terms.idxOf T) zeroSeed := by
    intro T
    have hmem : T ∈ C.terms := by simp [Committee.terms]
    rw [getD_overwriteList _ _ _ _ _ (List.idxOf_lt_length_of_mem hmem), List.getElem_idxOf]
    split_ifs <;> rfl
  have hP : ∀ j : C.Party, (overwriteList (fun j => if h : j = i then none else if j ∈ D.1 then none
      else some (pr (C.pairOf i j (Ne.symm h)))) zeroSeed C.parties pair).getD j.val zeroSeed =
      if h : j = i then pair.getD j.val zeroSeed else if j ∈ D.1 then pair.getD j.val zeroSeed else
        pr (C.pairOf i j (Ne.symm h)) := by
    intro j
    have hlt : j.val < C.parties.length := by simp [Committee.parties]
    have hj : C.parties[j.val]'hlt = j := Fin.ext (by simp [Committee.parties])
    rw [getD_overwriteList _ _ _ _ _ hlt, hj]
    split_ifs <;> rfl
  simp only [fixKeys, hT, hP]

/-- The keys of an honest operator with the private values `t` and `pr` are `hiddenKeys` of its
keys with other pair keys. -/
private theorem keysOf_fixKeys {D : Coalition C} {i : C.Party} (hi : i ∉ D.1) (t : C.Term → Seed)
    (pr : C.Pair → Seed) (t₀ : C.Term → Seed) (pr₀ : C.Pair → Seed)
    (k : Seed × (C.Term → Seed) × (C.Party → Seed)) :
    keysOf (fixKeys D i t pr k) = ThresholdLeanXmss.Mpc.hiddenKeys D t pr i (keysOf (fixKeys D i t₀ pr₀ k)) := by
  simp only [keysOf, ThresholdLeanXmss.Mpc.hiddenKeys, dealtKeys, fixKeys, Tsig.Keys.mk.injEq, true_and]
  constructor
  · funext T
    by_cases hc : i ∈ C.holders T ∧ ¬ KnownTo D.1 T
    · simp [hc]
    · have : KnownTo D.1 T ∨ i ∉ C.holders T := by tauto
      simp [hc, this]
  · funext j
    by_cases hj : j = i
    · simp [hj]
    · by_cases hjD : j ∈ D.1
      · simp [hj, hjD]
      · simp [hj, hjD, hi]

private theorem localStep_map {α β : Type} (f : α → β) (oa : OracleComp (unifSpec + hs) α) :
    (localStep (f <$> oa) : PartyM hs C E RealSpec β) = f <$> localStep oa := by
  apply OptionT.ext
  simp [localStep, OptionT.run_map, OptionT.run_lift]

/-- **The ideal seed generation reads its pair keys only in its output**. -/
private theorem seedGenIdeal_pair (hash : Hash C (OracleComp (unifSpec + hs))) (D : Coalition C)
    (c : C.Party → C.Party → Seed) (t : C.Term → Seed) (pr pr₀ : C.Pair → Seed) {i : C.Party}
    (hi : i ∉ D.1) (own : Parts C) :
    (seedGenIdeal hash D ⟨c, t, pr⟩ i own : PartyM hs C E RealSpec _) =
      (fun out => (ThresholdLeanXmss.Mpc.hiddenKeys D t pr i out.1, out.2)) <$> seedGenIdeal hash D ⟨c, t, pr₀⟩ i own := by
  unfold seedGenIdeal idealCommit idealReveal idealEcho
  simp only [deriveKeysIdeal_eq_fixKeys hash D c t t pr (fun _ => zeroSeed),
    deriveKeysIdeal_eq_fixKeys hash D c t t pr₀ (fun _ => zeroSeed), localStep_map, map_bind,
    bind_map_left, map_pure, keysOf_fixKeys hi t pr t pr₀]
  rfl

/-- The seed phase of the program family `program`, with the views as a ghost output. -/
def phaseWith (hash : Hash C (OracleComp (unifSpec + hs))) (D : Coalition C) (A : NetAdversary hs C E)
    (program : C.Party → PartyM hs C E RealSpec (Tsig.Keys C × (C.Party → Parts C))) :
    OracleComp (unifSpec + hs) ((A.State × (C.Party → Option (Tsig.Keys C)) × Bool) ×
      (C.Party → Option (C.Party → Parts C))) := do
  let state ← A.start
  let (state, out) ← executePhase publicRoles D A setupRounds state program
  let keys := fun i => (out i).map Prod.fst
  let (state, ok) ← voteRound publicRoles D A state fun i => (keys i).map fun k =>
    hash.voteSeed k.publicParam
  pure ((state, keys, ok), fun i => (out i).map Prod.snd)

/-- A phase whose honest programs map their keys keeps the vote and maps its held keys, when the
maps keep the public parameter. -/
private theorem phaseWith_mapKeys (hash : Hash C (OracleComp (unifSpec + hs))) (D : Coalition C)
    (A : NetAdversary hs C E) (f : C.Party → Tsig.Keys C → Tsig.Keys C)
    (hf : ∀ i k, (f i k).publicParam = k.publicParam)
    {program program' : C.Party → PartyM hs C E RealSpec (Tsig.Keys C × (C.Party → Parts C))}
    (h : ∀ i, i ∉ D.1 → program i = (fun out => (f i out.1, out.2)) <$> program' i) :
    phaseWith hash D A program =
      (fun r => ((r.1.1, fun i => (r.1.2.1 i).map (f i), r.1.2.2), r.2)) <$>
        phaseWith hash D A program' := by
  unfold phaseWith
  simp only [map_bind]
  refine bind_congr fun state => ?_
  rw [executePhase_congr_honest publicRoles D A setupRounds state _ (fun i =>
      (fun out => (f i out.1, out.2)) <$> program' i) h,
    executePhase_mapParty, bind_map_left]
  refine bind_congr fun r => ?_
  simp only [Option.map_map, Function.comp_def, map_pure, hf]

private theorem seedPhaseIdealWith_eq_phaseWith (hash : Hash C (OracleComp (unifSpec + hs)))
    (D : Coalition C) (priv : SeedPriv C) (A : NetAdversary hs C E) (own : C.Party → Parts C) :
    seedPhaseIdealWith hash D priv A own =
      phaseWith hash D A fun i => seedGenIdeal hash D priv i (own i) := rfl

/-- The phase with the pair keys `pr` is the phase with the pair keys `pr₀` and `hiddenKeys` on
each held key. -/
private theorem seedPhaseIdealWith_pair (hash : Hash C (OracleComp (unifSpec + hs))) (D : Coalition C)
    (c : C.Party → C.Party → Seed) (t : C.Term → Seed) (pr pr₀ : C.Pair → Seed)
    (A : NetAdversary hs C E) (own : C.Party → Parts C) :
    seedPhaseIdealWith hash D ⟨c, t, pr⟩ A own =
      (fun r => ((r.1.1, fun i => (r.1.2.1 i).map (ThresholdLeanXmss.Mpc.hiddenKeys D t pr i), r.1.2.2), r.2)) <$>
        seedPhaseIdealWith hash D ⟨c, t, pr₀⟩ A own := by
  rw [seedPhaseIdealWith_eq_phaseWith, seedPhaseIdealWith_eq_phaseWith]
  exact phaseWith_mapKeys hash D A (fun i => ThresholdLeanXmss.Mpc.hiddenKeys D t pr i) (fun _ _ => rfl)
    fun i hi => seedGenIdeal_pair hash D c t pr pr₀ hi (own i)

/-- The shared terms of `i` and `j` include a term that the coalition lacks. -/
def HiddenList (D : Coalition C) (i j : C.Party) : Prop :=
  ∃ T ∈ sharedTerms i j, ¬ KnownTo D.1 T

/-- The seeds of the derived keys at the terms that the coalition holds, and `zeroSeed` at the
other terms. -/
def pubSeeds (D : Coalition C) (k : Seed × (C.Term → Seed) × (C.Party → Seed)) (T : C.Term) : Seed :=
  if KnownTo D.1 T then k.2.1 T else zeroSeed

/-- The echo of operator `i` to operator `j` with the seeds of the known shared terms in place of
the hash of the shared keys, when the shared terms include a hidden term. -/
def echoInputOf (D : Coalition C) (i : C.Party) (k : Seed × (C.Term → Seed) × (C.Party → Seed))
    (shared : List Seed) (j : C.Party) : List Seed :=
  if HiddenList D i j then [k.1] ++ (sharedTerms i j).map (pubSeeds D k) else echoOf .seedGen k shared j

section EchoProgram

variable (hash : Hash C (OracleComp (unifSpec + hs))) (D : Coalition C) (priv : SeedPriv C)
  (sharedOf : C.Party → Seed × (C.Term → Seed) × (C.Party → Seed) → OracleComp (unifSpec + hs) (List Seed))

/-- The echoes on the inputs of operator `i` as its outbox. -/
def inputOut (i : C.Party) (keys : Seed × (C.Term → Seed) × (C.Party → Seed)) (shared : List Seed) :
    Mail C E :=
  fun j => if j = i then none else some (.hashes (echoInputOf D i keys shared j))

/-- The operator checks the echoes on their inputs after the reveal round. -/
def inputEcho (i : C.Party) (keys : Seed × (C.Term → Seed) × (C.Party → Seed)) (shared : List Seed)
    (view : C.Party → Parts C) (received : Mail C E) :
    PartyM hs C E RealSpec (Tsig.Keys C × (C.Party → Parts C)) := do
  require (∀ j, j ≠ i → Msg.hashesOf (received j) = echoInputOf D i keys shared j)
  pure (keysOf keys, view)

/-- The seed generation with the echo on the inputs after the reveal round, with the shared keys
of `sharedOf`. -/
def inputReveal (i : C.Party) (own : Parts C) (committed revealed : Mail C E) :
    PartyM hs C E RealSpec (Tsig.Keys C × (C.Party → Parts C)) := do
  let opens ← localStep (idealOpens hash D priv i revealed)
  require (∀ j, j ≠ i → (Msg.hashesOf (revealed j)).length = (revealTo .seedGen own j i).length ∧
    [opens.getD j.val zeroSeed] = Msg.hashesOf (committed j))
  let keys ← localStep (deriveKeysIdeal hash D priv i (viewOf i own revealed))
  let shared ← localStep (sharedOf i keys)
  let received ← exchange (inputOut D i keys shared)
  inputEcho D i keys shared (viewOf i own revealed) received

/-- The seed generation with the echo on the inputs after the commit round. -/
def inputCommit (i : C.Party) (own : Parts C) (committed : Mail C E) :
    PartyM hs C E RealSpec (Tsig.Keys C × (C.Party → Parts C)) := do
  let revealed ← exchange (revealOut i own)
  inputReveal hash D priv sharedOf i own committed revealed

/-- **The ideal seed generation with the echo on the inputs** and the shared keys of `sharedOf`. -/
def seedGenEcho (i : C.Party) (own : Parts C) :
    PartyM hs C E RealSpec (Tsig.Keys C × (C.Party → Parts C)) := do
  let commitments ← localStep (idealCommitments hash D priv i own)
  let committed ← exchange (commitOut i commitments)
  inputCommit hash D priv sharedOf i own committed

end EchoProgram

/-- The shared keys of operator `i` with no hash of a list with a hidden term. -/
def inputShared (hash : Hash C (OracleComp (unifSpec + hs))) (D : Coalition C) (i : C.Party)
    (keys : Seed × (C.Term → Seed) × (C.Party → Seed)) : OracleComp (unifSpec + hs) (List Seed) :=
  C.parties.mapM fun j => if HiddenList D i j then pure zeroSeed else
    hash.sharedKeys .seedGen ((sharedTerms i j).map (pubSeeds D keys))

/-- **The ideal seed generation with the echo on the inputs**. No hash of a list of shared keys
with a hidden term, and the check of each such echo on the seeds of the known shared terms. -/
def seedGenInput (hash : Hash C (OracleComp (unifSpec + hs))) (D : Coalition C) (priv : SeedPriv C)
    (i : C.Party) (own : Parts C) : PartyM hs C E RealSpec (Tsig.Keys C × (C.Party → Parts C)) :=
  seedGenEcho hash D priv (inputShared hash D) i own

private theorem pubSeeds_fixKeys (D : Coalition C) (i : C.Party) (t : C.Term → Seed) (pr : C.Pair → Seed)
    (k : Seed × (C.Term → Seed) × (C.Party → Seed)) : pubSeeds D (fixKeys D i t pr k) = pubSeeds D k := by
  funext T
  by_cases hT : KnownTo D.1 T <;> simp [pubSeeds, fixKeys, hT]

private theorem echoInputOf_fixKeys (D : Coalition C) (i : C.Party) (t : C.Term → Seed) (pr : C.Pair → Seed)
    (k : Seed × (C.Term → Seed) × (C.Party → Seed)) (shared : List Seed) (j : C.Party) :
    echoInputOf D i (fixKeys D i t pr k) shared j = echoInputOf D i k shared j := by
  simp only [echoInputOf, echoOf, ↓reduceIte, pubSeeds_fixKeys]
  rfl

private theorem seedGenInput_keys_base (hash : Hash C (OracleComp (unifSpec + hs))) (D : Coalition C)
    (c : C.Party → C.Party → Seed) (t t₀ tb : C.Term → Seed) (pr pr₀ prb : C.Pair → Seed)
    {i : C.Party} (hi : i ∉ D.1) (own : Parts C) :
    (seedGenInput hash D ⟨c, t, pr⟩ i own : PartyM hs C E RealSpec _) =
      (fun out => (ThresholdLeanXmss.Mpc.hiddenKeys D t pr i out.1, out.2)) <$> seedGenInput hash D ⟨c, t₀, pr₀⟩ i own := by
  unfold seedGenInput seedGenEcho inputCommit inputReveal inputEcho inputShared inputOut
  simp only [deriveKeysIdeal_eq_fixKeys hash D c t tb pr prb,
    deriveKeysIdeal_eq_fixKeys hash D c t₀ tb pr₀ prb, localStep_map, map_bind,
    bind_map_left, map_pure, keysOf_fixKeys hi t pr t₀ pr₀, pubSeeds_fixKeys, echoInputOf_fixKeys]
  rfl

/-- **The ideal seed generation with the echo on the inputs reads its term values and pair keys
only in its output**. -/
private theorem seedGenInput_keys (hash : Hash C (OracleComp (unifSpec + hs))) (D : Coalition C)
    (c : C.Party → C.Party → Seed) (t t₀ : C.Term → Seed) (pr pr₀ : C.Pair → Seed)
    {i : C.Party} (hi : i ∉ D.1) (own : Parts C) :
    (seedGenInput hash D ⟨c, t, pr⟩ i own : PartyM hs C E RealSpec _) =
      (fun out => (ThresholdLeanXmss.Mpc.hiddenKeys D t pr i out.1, out.2)) <$> seedGenInput hash D ⟨c, t₀, pr₀⟩ i own :=
  seedGenInput_keys_base hash D c t t₀ (fun _ => zeroSeed) pr pr₀ (fun _ => zeroSeed) hi own

end Structure

variable (C) in
/-- **Resampling error**. Comparing each of the held and fresh runs with the run on echo inputs
costs one `echoInputError`. -/
def seedPhaseIdealCountedError (qPhase : ℕ) : ℝ :=
  ((C.n * C.n * (qPhase + C.n * C.n) : ℕ) : ℝ) / 2 ^ 255 + (((C.n * C.n) ^ 2 : ℕ) : ℝ) / 2 ^ 256

variable (C) (E) in
/-- **Resampling of hidden values**. Under the network query budgets, replacing the held hidden
values by fresh ones changes acceptance by at most `seedPhaseIdealCountedError`. -/
def SeedPhaseIdealResamplesCounted : Prop :=
  ∀ (D : Coalition C) (net : NetAdversary HashSpec C E) (start step : ℕ),
    IsQueryBoundP net.start (IsNetHash HashSpec) start →
    (∀ state sent, IsQueryBoundP (net.round state sent) (IsNetHash HashSpec) step) →
    ∀ rest : net.State × (C.Party → Option (Tsig.Keys C)) × Bool →
        OracleComp (unifSpec + StreamWorld HashSpec C) Bool,
      |streamAccepts (baseCache Th) (seedPhaseIdeal aes D net >>= rest) -
        streamAccepts (baseCache Th) (resampledPhase D (seedPhaseIdeal aes D net) >>= rest)| ≤
        seedPhaseIdealCountedError C (start + (setupRounds + 1) * step)

/-- The count of `seedPhaseIdealCountedError_le` in natural numbers. -/
private theorem idealCounted_count {qPhase tail q n2 X S : ℕ} (hq : qPhase + tail ≤ q)
    (hX : n2 ≤ X) (hS : X + n2 ≤ S) :
    4 * ((qPhase + tail) * X) + 2 * X ^ 2 + (4 * (n2 * (qPhase + n2)) + 2 * n2 ^ 2) ≤
      2 * (q + S) ^ 2 := by
  have hsum : qPhase + tail + X + n2 ≤ q + S := by omega
  have hsq : (qPhase + tail + X + n2) ^ 2 ≤ (q + S) ^ 2 := Nat.pow_le_pow_left hsum 2
  have hQ : n2 * qPhase ≤ n2 * (qPhase + tail) := Nat.mul_le_mul_left _ (by omega)
  have hXn : n2 * n2 ≤ X * n2 := Nat.mul_le_mul_right _ hX
  nlinarith [hsq, hQ, hXn]

/-- The errors of the ideal route with the counted fresh step add up to at most
`seedGenHashError`. -/
private theorem seedPhaseIdealCountedError_le {qPhase tail q : ℕ} (hq : qPhase + tail ≤ q) :
    2 * seedPhaseIdealError C qPhase tail + seedPhaseIdealCountedError C qPhase ≤
      seedGenHashError C q := by
  have hS : C.n * C.n + seedHideCells C + C.n * C.n ≤ seedGenSecrets C := by
    have hn2 : C.n * C.n ≤ C.n * (1 + termCount C + C.n) := Nat.mul_le_mul_left _ (by omega)
    unfold seedGenSecrets seedHideCells
    rw [sq]
    omega
  have hcount := idealCounted_count (n2 := C.n * C.n) hq (Nat.le_add_right _ _) hS
  unfold seedPhaseIdealError seedPhaseIdealCountedError seedGenHashError
  generalize (qPhase + tail) * (C.n * C.n + seedHideCells C) = A at hcount ⊢
  generalize (C.n * C.n + seedHideCells C) ^ 2 = B at hcount ⊢
  generalize C.n * C.n * (qPhase + C.n * C.n) = P at hcount ⊢
  generalize (C.n * C.n) ^ 2 = Z at hcount ⊢
  generalize (q + seedGenSecrets C) ^ 2 = W at hcount ⊢
  have hR : (4 * (A : ℝ) + 2 * B + (4 * P + 2 * Z)) ≤ 2 * W := by exact_mod_cast hcount
  have e1 : 2 * ((A : ℝ) / 2 ^ 256 + (B : ℝ) / 2 ^ 257) + ((P : ℝ) / 2 ^ 255 + (Z : ℝ) / 2 ^ 256) =
      (4 * (A : ℝ) + 2 * B + (4 * P + 2 * Z)) / 2 ^ 257 := by
    field_simp
    ring
  have e2 : (W : ℝ) / 2 ^ 256 = 2 * W / 2 ^ 257 := by
    field_simp
  rw [e1, e2]
  exact div_le_div_of_nonneg_right hR (by positivity)

private theorem abs_sub_le_of_three {a b c d e1 e2 e : ℝ} (h1 : |a - b| ≤ e1) (h2 : |b - c| ≤ e2)
    (h3 : |d - c| ≤ e1) (h : 2 * e1 + e2 ≤ e) : |a - d| ≤ e := by
  rw [abs_sub_comm] at h3
  linarith [abs_sub_le a b d, abs_sub_le b c d]

/-- `SeedPhaseResamples` from the counted fresh step of the ideal seed phase. -/
theorem seedPhaseResamples_of_counted (counted : SeedPhaseIdealResamplesCounted C E aes Th) :
    SeedPhaseResamples C E aes Th := by
  intro D net start step tail q hq hstart hstep rest hrest
  have h1 := seedPhaseIdealRest aes Th D net start step tail hstart hstep rest hrest
  have h2 := counted D net start step hstart hstep rest
  have h3 := seedPhaseIdealRest aes Th D net start step tail hstart hstep (resampleRest D rest)
    (resampleRest_bound D rest hrest fun _ => id)
  rw [resampledPhase_bind_eq] at h2
  rw [resampledPhase_bind_eq D (seedPhase (hiddenHash (romHash C aes) D) D (liftNet net)) rest]
  have total := seedPhaseIdealCountedError_le (C := C) (qPhase := start + (setupRounds + 1) * step)
    (tail := tail) (by omega)
  exact abs_sub_le_of_three h1 h2 h3 total

/-- The result of a phase with the held key of each operator under `hiddenKeys`. -/
def keysWith (D : Coalition C) (t : C.Term → Seed) (pr : C.Pair → Seed) {σ : Type}
    (z : σ × (C.Party → Option (Tsig.Keys C)) × Bool) : σ × (C.Party → Option (Tsig.Keys C)) × Bool :=
  (z.1, fun i => (z.2.1 i).map (ThresholdLeanXmss.Mpc.hiddenKeys D t pr i), z.2.2)

/-- The ideal seed phase with the commitment values `c` and the term values `t`, and with no pair
keys. The term values reach the run only in the hashes of the shared keys. -/
def echoPhase (D : Coalition C) (net : NetAdversary HashSpec C E) (own : C.Party → Parts C)
    (c : C.Party → C.Party → Seed) (t : C.Term → Seed) :
    OracleComp (unifSpec + StreamWorld HashSpec C)
      (net.State × (C.Party → Option (Tsig.Keys C)) × Bool) :=
  Prod.fst <$> seedPhaseIdealWith (hiddenHash (romHash C aes) D) D ⟨c, t, fun _ => zeroSeed⟩
    (liftNet net) own

/-- The draws of the parts, the commitment values, the term values and the pair keys before a
computation. -/
def drawIdeal {β : Type} (k : (C.Party → Parts C) → (C.Party → C.Party → Seed) → (C.Term → Seed) →
    (C.Pair → Seed) → OracleComp (unifSpec + StreamWorld HashSpec C) β) :
    OracleComp (unifSpec + StreamWorld HashSpec C) β := do
  let own ← liftComp (allParts (C := C)) _
  let c ← liftComp ((fun s i j => Tsig.lanes4 (s i j)) <$> ($ᵗ (C.Party → C.Party → BitVec 256))) _
  let t ← liftComp (sampleSeeds (C := C)) _
  let pr ← liftComp (samplePairKeys (C := C)) _
  k own c t pr

/-- **Ideal phase with held hidden values**. After `echoPhase`, write the sampled term seeds
and pair keys into the held keys. -/
def heldPhase (D : Coalition C) (net : NetAdversary HashSpec C E) :
    OracleComp (unifSpec + StreamWorld HashSpec C)
      (net.State × (C.Party → Option (Tsig.Keys C)) × Bool) :=
  drawIdeal fun own c t pr => keysWith D t pr <$> echoPhase aes D net own c t

/-- **Ideal phase with fresh hidden values**. After `echoPhase`, sample fresh term seeds and
pair keys for the held keys. -/
def freshPhase (D : Coalition C) (net : NetAdversary HashSpec C E) :
    OracleComp (unifSpec + StreamWorld HashSpec C)
      (net.State × (C.Party → Option (Tsig.Keys C)) × Bool) :=
  drawIdeal fun own c t _ => echoPhase aes D net own c t >>= fun z =>
    liftComp (sampleSeeds (C := C)) _ >>= fun fresh =>
      liftComp (samplePairKeys (C := C)) _ >>= fun pairs => pure (keysWith D fresh pairs z)

/-- The ideal seed phase uses the hidden values of its draw in the held keys. -/
theorem seedPhaseIdeal_eq_heldPhase (D : Coalition C) (net : NetAdversary HashSpec C E) :
    seedPhaseIdeal aes D net = heldPhase aes D net := by
  unfold seedPhaseIdeal heldPhase drawIdeal samplePriv echoPhase
  simp only [liftComp_bind, liftComp_map, liftComp_pure, bind_assoc, bind_map_left, pure_bind]
  refine bind_congr fun own => bind_congr fun c => bind_congr fun t => bind_congr fun pr => ?_
  rw [seedPhaseIdealWith_pair _ D (fun i j => Tsig.lanes4 (c i j)) t pr (fun _ => zeroSeed)]
  exact (Functor.map_map _ _ _).trans (Functor.map_map Prod.fst (keysWith D t pr) _).symm

private theorem resampledPhase_seedPhaseIdeal (D : Coalition C) (net : NetAdversary HashSpec C E) :
    resampledPhase D (seedPhaseIdeal aes D net) = freshPhase aes D net := by
  rw [seedPhaseIdeal_eq_heldPhase]
  unfold resampledPhase heldPhase freshPhase drawIdeal
  simp only [bind_assoc, bind_map_left]
  refine bind_congr fun own => bind_congr fun c => bind_congr fun t => bind_congr fun pr =>
    bind_congr fun z => bind_congr fun fresh => bind_congr fun pairs => ?_
  simp only [keysWith, map_hiddenKeys_hiddenKeys]

variable (C) (E) in
/-- **Hiding by the echo**. Under the network query budgets, replacing the held term values by
fresh ones changes acceptance by at most `seedPhaseIdealCountedError`. -/
def SeedPhaseEchoHides : Prop :=
  ∀ (D : Coalition C) (net : NetAdversary HashSpec C E) (start step : ℕ),
    IsQueryBoundP net.start (IsNetHash HashSpec) start →
    (∀ state sent, IsQueryBoundP (net.round state sent) (IsNetHash HashSpec) step) →
    ∀ rest : net.State × (C.Party → Option (Tsig.Keys C)) × Bool →
        OracleComp (unifSpec + StreamWorld HashSpec C) Bool,
      |streamAccepts (baseCache Th) (heldPhase aes D net >>= rest) -
        streamAccepts (baseCache Th) (freshPhase aes D net >>= rest)| ≤
        seedPhaseIdealCountedError C (start + (setupRounds + 1) * step)

/-- `SeedPhaseIdealResamplesCounted` from the hiding of the term values by the echo. -/
theorem seedPhaseIdealResamplesCounted_of_echo (echo : SeedPhaseEchoHides C E aes Th) :
    SeedPhaseIdealResamplesCounted C E aes Th := by
  intro D net start step hstart hstep rest
  rw [resampledPhase_seedPhaseIdeal, seedPhaseIdeal_eq_heldPhase]
  exact echo D net start step hstart hstep rest

/-- The ideal seed phase with the echo on the inputs, with the commitment values `c`, the term
values `t` and no pair keys. -/
def inputPhase (D : Coalition C) (net : NetAdversary HashSpec C E) (own : C.Party → Parts C)
    (c : C.Party → C.Party → Seed) (t : C.Term → Seed) :
    OracleComp (unifSpec + StreamWorld HashSpec C)
      (net.State × (C.Party → Option (Tsig.Keys C)) × Bool) :=
  Prod.fst <$> phaseWith (hiddenHash (romHash C aes) D) D (liftNet net) fun i =>
    seedGenInput (hiddenHash (romHash C aes) D) D ⟨c, t, fun _ => zeroSeed⟩ i (own i)

/-- `inputPhase` reads its term values only in its held keys. -/
private theorem inputPhase_terms (D : Coalition C) (net : NetAdversary HashSpec C E)
    (own : C.Party → Parts C) (c : C.Party → C.Party → Seed) (t : C.Term → Seed) :
    inputPhase aes D net own c t =
      keysWith D t (fun _ => zeroSeed) <$> inputPhase aes D net own c (fun _ => zeroSeed) := by
  unfold inputPhase
  rw [phaseWith_mapKeys _ D _ (fun i => ThresholdLeanXmss.Mpc.hiddenKeys D t (fun _ => zeroSeed) i) (fun _ _ => rfl)
    fun i hi => seedGenInput_keys _ D c t (fun _ => zeroSeed) (fun _ => zeroSeed) (fun _ => zeroSeed)
      hi (own i)]
  exact (Functor.map_map _ _ _).trans (Functor.map_map Prod.fst (keysWith D t _) _).symm

variable (C) in
/-- **Echo input error**. The bound counts calls that hit a hidden echo cell and collisions
between hidden echo cells. Each ordered pair of operators contributes at most one hidden
cell. -/
def echoInputError (qPhase : ℕ) : ℝ :=
  ((C.n * C.n * (qPhase + C.n * C.n) : ℕ) : ℝ) / 2 ^ 256 + (((C.n * C.n) ^ 2 : ℕ) : ℝ) / 2 ^ 257

private theorem seedPhaseIdealCountedError_eq (qPhase : ℕ) :
    seedPhaseIdealCountedError C qPhase = 2 * echoInputError C qPhase := by
  unfold seedPhaseIdealCountedError echoInputError
  rw [show (2 : ℝ) ^ 257 = 2 ^ 256 * 2 from pow_succ 2 256,
    show (2 : ℝ) ^ 256 = 2 ^ 255 * 2 from pow_succ 2 255]
  ring

variable (C) (E) in
/-- **Comparison of echo digests and inputs**. Under the network query budgets, using input
comparisons changes acceptance by at most `echoInputError`, even if the continuation reads
the draws. -/
def SeedPhaseEchoInput : Prop :=
  ∀ (D : Coalition C) (net : NetAdversary HashSpec C E) (start step : ℕ),
    IsQueryBoundP net.start (IsNetHash HashSpec) start →
    (∀ state sent, IsQueryBoundP (net.round state sent) (IsNetHash HashSpec) step) →
    ∀ k : (C.Party → Parts C) → (C.Party → C.Party → Seed) → (C.Term → Seed) → (C.Pair → Seed) →
        net.State × (C.Party → Option (Tsig.Keys C)) × Bool →
          OracleComp (unifSpec + StreamWorld HashSpec C) Bool,
      |streamAccepts (baseCache Th) (drawIdeal fun own c t pr =>
          echoPhase aes D net own c t >>= k own c t pr) -
        streamAccepts (baseCache Th) (drawIdeal fun own c t pr =>
          inputPhase aes D net own c t >>= k own c t pr)| ≤
        echoInputError C (start + (setupRounds + 1) * step)

/-- Coins before a computation in the world, as coins before its run. -/
theorem run'_coins_bind {α β : Type} (x : ProbComp α)
    (g : α → OracleComp (unifSpec + StreamWorld HashSpec C) β) (w : World HashSpec C) :
    (simulateQ worldImpl (liftComp x _ >>= g)).run' w =
      x >>= fun a => (simulateQ worldImpl (g a)).run' w := by
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, run_liftComp_coins, map_bind,
    bind_map_left]

/-- Coins commute with a computation in the world. -/
private theorem run'_coins_swap {α β γ : Type} (x : ProbComp α)
    (oa : OracleComp (unifSpec + StreamWorld HashSpec C) β)
    (f : α → β → OracleComp (unifSpec + StreamWorld HashSpec C) γ) (w : World HashSpec C) :
    (simulateQ worldImpl (liftComp x _ >>= fun a => oa >>= f a)).run' w =ᵈ
      (simulateQ worldImpl (oa >>= fun b => liftComp x _ >>= fun a => f a b)).run' w := by
  rw [run'_coins_bind]
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, run_liftComp_coins, map_bind,
    bind_map_left]
  exact EvalDistEq.bind_bind_swap x _ _

/-- Two draws of coins commute with a computation in the world. -/
private theorem run'_coins_swap_two {α α' β γ : Type} (x : ProbComp α) (y : ProbComp α')
    (oa : OracleComp (unifSpec + StreamWorld HashSpec C) β)
    (f : α → α' → β → OracleComp (unifSpec + StreamWorld HashSpec C) γ) (w : World HashSpec C) :
    (simulateQ worldImpl (liftComp x _ >>= fun a => liftComp y _ >>= fun b => oa >>= f a b)).run' w =ᵈ
      (simulateQ worldImpl (oa >>= fun z => liftComp x _ >>= fun a => liftComp y _ >>= fun b =>
        f a b z)).run' w := by
  refine EvalDistEq.trans ?_ (run'_coins_swap x oa (fun a z => liftComp y _ >>= fun b => f a b z) w)
  rw [run'_coins_bind, run'_coins_bind]
  exact EvalDistEq.bind_right x fun a => run'_coins_swap y oa (f a) w

private theorem keysWith_keysWith (D : Coalition C) (t t' : C.Term → Seed) (pr pr' : C.Pair → Seed)
    {σ : Type} (z : σ × (C.Party → Option (Tsig.Keys C)) × Bool) :
    keysWith D t pr (keysWith D t' pr' z) = keysWith D t pr z := by
  simp only [keysWith, map_hiddenKeys_hiddenKeys]

/-- The term values and pair keys drawn before a phase that does not read them and fresh ones
drawn after it give one law, when they reach the rest only through `keysWith`. -/
private theorem run'_drawIdeal_fresh {σ : Type} (D : Coalition C)
    (P : (C.Party → Parts C) → (C.Party → C.Party → Seed) →
      OracleComp (unifSpec + StreamWorld HashSpec C) (σ × (C.Party → Option (Tsig.Keys C)) × Bool))
    (rest : σ × (C.Party → Option (Tsig.Keys C)) × Bool →
      OracleComp (unifSpec + StreamWorld HashSpec C) Bool) (w : World HashSpec C) :
    (simulateQ worldImpl (drawIdeal fun own c t pr =>
        P own c >>= fun z => rest (keysWith D t pr z))).run' w =ᵈ
      (simulateQ worldImpl (drawIdeal fun own c (_ : C.Term → Seed) (_ : C.Pair → Seed) =>
        P own c >>= fun z => liftComp (sampleSeeds (C := C)) _ >>= fun fresh =>
          liftComp (samplePairKeys (C := C)) _ >>= fun pairs =>
            rest (keysWith D fresh pairs z))).run' w := by
  unfold drawIdeal
  simp only [run'_coins_bind]
  refine EvalDistEq.bind_right _ fun own => EvalDistEq.bind_right _ fun c => ?_
  refine EvalDistEq.trans ?_ ((EvalDistEq.bind_const _ _).trans (EvalDistEq.bind_const _ _)).symm
  have fold : (sampleSeeds (C := C) >>= fun t => samplePairKeys (C := C) >>= fun pr =>
      (simulateQ worldImpl (P own c >>= fun z => rest (keysWith D t pr z))).run' w) =
      (simulateQ worldImpl (liftComp (sampleSeeds (C := C)) _ >>= fun t =>
        liftComp (samplePairKeys (C := C)) _ >>= fun pr =>
          P own c >>= fun z => rest (keysWith D t pr z))).run' w := by
    simp only [run'_coins_bind]
  rw [fold]
  exact run'_coins_swap_two _ _ _ (fun t pr z => rest (keysWith D t pr z)) w

private theorem drawIdeal_inputPhase (D : Coalition C) (net : NetAdversary HashSpec C E) {β : Type}
    (k : (C.Term → Seed) → (C.Pair → Seed) → net.State × (C.Party → Option (Tsig.Keys C)) × Bool →
      OracleComp (unifSpec + StreamWorld HashSpec C) β) :
    drawIdeal (fun own c t pr => inputPhase aes D net own c t >>= k t pr) =
      drawIdeal fun own c t pr => inputPhase aes D net own c (fun _ => zeroSeed) >>= fun z =>
        k t pr (keysWith D t (fun _ => zeroSeed) z) := by
  unfold drawIdeal
  refine bind_congr fun own => bind_congr fun c => bind_congr fun t => bind_congr fun pr => ?_
  dsimp only
  rw [inputPhase_terms aes D net own c t, bind_map_left]

/-- The term values and pair keys drawn before `inputPhase` and the fresh ones drawn after it give
one law of acceptance. -/
private theorem streamAccepts_inputPhase_fresh (D : Coalition C) (net : NetAdversary HashSpec C E)
    (rest : net.State × (C.Party → Option (Tsig.Keys C)) × Bool →
      OracleComp (unifSpec + StreamWorld HashSpec C) Bool) :
    streamAccepts (baseCache Th) (drawIdeal fun own c t pr =>
        inputPhase aes D net own c t >>= fun z => rest (keysWith D t pr z)) =
      streamAccepts (baseCache Th) (drawIdeal fun own c t (_ : C.Pair → Seed) =>
        inputPhase aes D net own c t >>= fun z =>
          liftComp (sampleSeeds (C := C)) _ >>= fun fresh =>
            liftComp (samplePairKeys (C := C)) _ >>= fun pairs => rest (keysWith D fresh pairs z)) := by
  rw [streamAccepts_eq_world, streamAccepts_eq_world,
    drawIdeal_inputPhase aes D net fun t pr z => rest (keysWith D t pr z),
    drawIdeal_inputPhase aes D net fun _ _ z => liftComp (sampleSeeds (C := C)) _ >>= fun fresh =>
      liftComp (samplePairKeys (C := C)) _ >>= fun pairs => rest (keysWith D fresh pairs z)]
  simp only [keysWith_keysWith]
  exact congrArg ENNReal.toReal ((run'_drawIdeal_fresh D
    (fun own c => inputPhase aes D net own c (fun _ => zeroSeed)) rest _).prEvent_eq _)

/-- `SeedPhaseEchoHides` from the step from the echo on the digests to the echo on the inputs. -/
theorem seedPhaseEchoHides_of_input (input : SeedPhaseEchoInput C E aes Th) :
    SeedPhaseEchoHides C E aes Th := by
  intro D net start step hstart hstep rest
  have held : heldPhase aes D net >>= rest =
      drawIdeal fun own c t pr => echoPhase aes D net own c t >>= fun z => rest (keysWith D t pr z) := by
    unfold heldPhase drawIdeal
    simp only [bind_assoc, bind_map_left]
  have fresh : freshPhase aes D net >>= rest =
      drawIdeal fun own c t (_ : C.Pair → Seed) => echoPhase aes D net own c t >>= fun z =>
        liftComp (sampleSeeds (C := C)) _ >>= fun fresh =>
          liftComp (samplePairKeys (C := C)) _ >>= fun pairs => rest (keysWith D fresh pairs z) := by
    unfold freshPhase drawIdeal
    simp only [bind_assoc, pure_bind]
  have h1 := input D net start step hstart hstep fun _ _ t pr z => rest (keysWith D t pr z)
  have h2 := input D net start step hstart hstep fun _ _ _ _ z =>
    liftComp (sampleSeeds (C := C)) _ >>= fun fresh =>
      liftComp (samplePairKeys (C := C)) _ >>= fun pairs => rest (keysWith D fresh pairs z)
  have h3 := streamAccepts_inputPhase_fresh aes Th D net rest
  beta_reduce at h1 h2
  rw [held, fresh, seedPhaseIdealCountedError_eq]
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

section EchoStages

open ThresholdLeanXmss.Dkg

variable {ι : Type} {hs : OracleSpec ι} (hash : Hash C (OracleComp (unifSpec + hs))) (D : Coalition C)
  (priv : SeedPriv C)
  (sharedOf : C.Party → Seed × (C.Term → Seed) × (C.Party → Seed) → OracleComp (unifSpec + hs) (List Seed))

private theorem advance_seedGenEcho (i : C.Party) (own : Parts C) :
    advance (seedGenEcho (E := E) hash D priv sharedOf i own).run =
      idealCommitments hash D priv i own >>= fun cs =>
        pure (.wait (commitOut i cs) (exchangeResume (inputCommit hash D priv sharedOf i own))) := by
  unfold seedGenEcho
  rw [advance_localStep_bind]
  refine bind_congr fun cs => ?_
  rw [advance_exchange_bind]

private theorem advance_inputCommit (i : C.Party) (own : Parts C) (inbox : Mail C E) :
    advance (exchangeResume (inputCommit hash D priv sharedOf i own) inbox) =
      if Aborts inbox then pure (.done none) else
        pure (.wait (revealOut i own) (exchangeResume (inputReveal hash D priv sharedOf i own inbox))) := by
  unfold exchangeResume Aborts
  split_ifs with ha
  · rfl
  · unfold inputCommit
    rw [advance_exchange_bind]
    rfl

private theorem advance_inputReveal (i : C.Party) (own : Parts C) (committed revealed : Mail C E) :
    advance (exchangeResume (inputReveal hash D priv sharedOf i own committed) revealed) =
      if Aborts revealed then pure (.done none) else
        idealOpens hash D priv i revealed >>= fun opens =>
          if RevealChecks i own committed revealed opens then
            deriveKeysIdeal hash D priv i (viewOf i own revealed) >>= fun keys =>
              sharedOf i keys >>= fun shared => pure (.wait (inputOut D i keys shared)
                (exchangeResume (inputEcho D i keys shared (viewOf i own revealed))))
          else pure (.done none) := by
  unfold exchangeResume Aborts
  split_ifs with ha
  · rfl
  · unfold inputReveal
    rw [advance_localStep_bind]
    refine bind_congr fun opens => ?_
    rw [advance_require_bind]
    unfold RevealChecks
    split_ifs with hc
    · rw [advance_localStep_bind]
      refine bind_congr fun keys => ?_
      rw [advance_localStep_bind]
      refine bind_congr fun shared => ?_
      rw [advance_exchange_bind]
      rfl
    · rfl

/-- The steps of the operators with the echo on the inputs before the commit round. -/
private def inputCommitSteps (own : C.Party → Parts C) (cs : C.Party → List Seed) (i : C.Party) :
    Step hs C E RealSpec (Tsig.Keys C × (C.Party → Parts C)) :=
  if i ∈ D.1 then .done none else
    .wait (commitOut i (cs i)) (exchangeResume (inputCommit hash D priv sharedOf i (own i)))

/-- The steps of the operators with the echo on the inputs before the reveal round. -/
private def inputRevealSteps (own : C.Party → Parts C) (ib : C.Party → Mail C E) (i : C.Party) :
    Step hs C E RealSpec (Tsig.Keys C × (C.Party → Parts C)) :=
  if i ∈ D.1 ∨ Aborts (ib i) then .done none else
    .wait (revealOut i (own i)) (exchangeResume (inputReveal hash D priv sharedOf i (own i) (ib i)))

/-- The step of operator `i` with the echo on the inputs before the echo round. -/
private def inputEchoStep (view : C.Party → Parts C)
    (y : Option ((Seed × (C.Term → Seed) × (C.Party → Seed)) × List Seed)) (i : C.Party) :
    Step hs C E RealSpec (Tsig.Keys C × (C.Party → Parts C)) :=
  match y with
  | none => .done none
  | some y => .wait (inputOut D i y.1 y.2) (exchangeResume (inputEcho D i y.1 y.2 view))

/-- The keys and the shared keys of operator `j` with the echo on the inputs after the reveal
round, or `none`. -/
private def inputRevealResult (own : C.Party → Parts C) (ib rev : C.Party → Mail C E) (j : C.Party) :
    OracleComp (unifSpec + hs) (Option ((Seed × (C.Term → Seed) × (C.Party → Seed)) × List Seed)) :=
  if j ∈ D.1 ∨ Aborts (ib j) then pure none else if Aborts (rev j) then pure none else
    idealOpens hash D priv j (rev j) >>= fun opens =>
      if RevealChecks j (own j) (ib j) (rev j) opens then
        deriveKeysIdeal hash D priv j (viewOf j (own j) (rev j)) >>= fun keys =>
          sharedOf j keys >>= fun shared => pure (some (keys, shared))
      else pure none

private theorem inputCommitSteps_isDone (own : C.Party → Parts C) (cs : C.Party → List Seed) (i : C.Party) :
    (inputCommitSteps (E := E) hash D priv sharedOf own cs i).isDone ↔ i ∈ D.1 := by
  unfold inputCommitSteps
  split_ifs with h <;> simp [Step.isDone, h]

private theorem inputCommitSteps_output (own : C.Party → Parts C) (cs : C.Party → List Seed) (i : C.Party) :
    (inputCommitSteps (E := E) hash D priv sharedOf own cs i).output = none := by
  unfold inputCommitSteps
  split_ifs <;> rfl

private theorem inputCommitSteps_outbox (sharedOf' : C.Party → Seed × (C.Term → Seed) × (C.Party → Seed) →
    OracleComp (unifSpec + hs) (List Seed)) (own : C.Party → Parts C) (cs : C.Party → List Seed)
    (i : C.Party) :
    (inputCommitSteps (E := E) hash D priv sharedOf own cs i).outbox =
      (inputCommitSteps (E := E) hash D priv sharedOf' own cs i).outbox := by
  unfold inputCommitSteps
  split_ifs <;> rfl

private theorem inputCommitSteps_delivered (sharedOf' : C.Party → Seed × (C.Term → Seed) × (C.Party → Seed) →
    OracleComp (unifSpec + hs) (List Seed)) (own : C.Party → Parts C) (cs : C.Party → List Seed)
    (i : C.Party) :
    (inputCommitSteps (E := E) hash D priv sharedOf own cs i).delivered =
      (inputCommitSteps (E := E) hash D priv sharedOf' own cs i).delivered := by
  unfold inputCommitSteps
  split_ifs <;> rfl

private theorem inputRevealSteps_isDone (own : C.Party → Parts C) (ib : C.Party → Mail C E) (i : C.Party) :
    (inputRevealSteps hash D priv sharedOf own ib i).isDone ↔ i ∈ D.1 ∨ Aborts (ib i) := by
  unfold inputRevealSteps
  split_ifs with h <;> simp [Step.isDone, h]

private theorem inputRevealSteps_output (own : C.Party → Parts C) (ib : C.Party → Mail C E) (i : C.Party) :
    (inputRevealSteps hash D priv sharedOf own ib i).output = none := by
  unfold inputRevealSteps
  split_ifs <;> rfl

private theorem inputRevealSteps_outbox (sharedOf' : C.Party → Seed × (C.Term → Seed) × (C.Party → Seed) →
    OracleComp (unifSpec + hs) (List Seed)) (own : C.Party → Parts C) (ib : C.Party → Mail C E)
    (i : C.Party) :
    (inputRevealSteps hash D priv sharedOf own ib i).outbox =
      (inputRevealSteps hash D priv sharedOf' own ib i).outbox := by
  unfold inputRevealSteps
  split_ifs <;> rfl

private theorem inputRevealSteps_delivered (sharedOf' : C.Party → Seed × (C.Term → Seed) × (C.Party → Seed) →
    OracleComp (unifSpec + hs) (List Seed)) (own : C.Party → Parts C) (ib : C.Party → Mail C E)
    (i : C.Party) :
    (inputRevealSteps hash D priv sharedOf own ib i).delivered =
      (inputRevealSteps hash D priv sharedOf' own ib i).delivered := by
  unfold inputRevealSteps
  split_ifs <;> rfl

private theorem resumeStep_inputCommitSteps (own : C.Party → Parts C) (cs : C.Party → List Seed)
    (ib : C.Party → Mail C E) (j : C.Party) :
    resumeStep (publicRoles (hs := hs)) D j (ib j) (inputCommitSteps hash D priv sharedOf own cs j) =
      pure (inputRevealSteps hash D priv sharedOf own ib j) := by
  unfold inputCommitSteps inputRevealSteps
  by_cases hj : j ∈ D.1
  · simp only [hj, ↓reduceIte, true_or, resumeStep]
  · simp only [hj, ↓reduceIte, false_or, resumeStep, publicRoles, advance_inputCommit]
    split_ifs <;> rfl

private theorem resumeStep_inputRevealSteps (own : C.Party → Parts C) (ib : C.Party → Mail C E)
    (sent : C.Party → C.Party → Option (Msg E)) (j : C.Party) :
    resumeStep (publicRoles (hs := hs)) D j
        (roundInbox D sent (inputRevealSteps hash D priv sharedOf own ib) j)
        (inputRevealSteps hash D priv sharedOf own ib j) =
      (fun y => inputEchoStep D
          (viewOf j (own j) (roundInbox D sent (inputRevealSteps hash D priv sharedOf own ib) j)) y j) <$>
        inputRevealResult hash D priv sharedOf own ib
          (roundInbox D sent (inputRevealSteps hash D priv sharedOf own ib)) j := by
  unfold inputRevealResult
  by_cases hd : j ∈ D.1 ∨ Aborts (ib j)
  · simp only [inputRevealSteps, hd, ↓reduceIte, resumeStep, map_pure]
    rfl
  · have hj : j ∉ D.1 := fun h => hd (Or.inl h)
    have hs : inputRevealSteps hash D priv sharedOf own ib j =
        .wait (revealOut j (own j)) (exchangeResume (inputReveal hash D priv sharedOf j (own j) (ib j))) := by
      simp only [inputRevealSteps, hd, ↓reduceIte]
    have hib : ¬ Aborts (ib j) := fun h => hd (Or.inr h)
    rw [hs]
    simp only [resumeStep, hj, hib, or_self, ↓reduceIte, publicRoles]
    rw [advance_inputReveal]
    split_ifs with ha
    · simp only [map_pure]
      rfl
    · simp only [map_bind]
      refine bind_congr fun opens => ?_
      split_ifs with hc
      · simp only [map_bind, map_pure]
        rfl
      · simp only [map_pure]
        rfl

/-- The first steps of the operators with the echo on the inputs are the steps before the commit
round. -/
private theorem startSteps_seedGenEcho (own : C.Party → Parts C) :
    startSteps publicRoles D (fun i => seedGenEcho (E := E) hash D priv sharedOf i (own i)) =
      (fun cs => inputCommitSteps hash D priv sharedOf own cs) <$> OverPermutation.sequenceFin
        (fun i => if i ∈ D.1 then pure [] else idealCommitments hash D priv i (own i)) := by
  unfold startSteps
  refine Eq.trans ?_ (sequenceFin_map_pi (fun j c => if j ∈ D.1 then Step.done none else
    Step.wait (commitOut j c) (exchangeResume (inputCommit hash D priv sharedOf j (own j)))) _).symm
  congr 1
  funext i
  by_cases hi : i ∈ D.1
  · simp only [hi, ↓reduceIte, map_pure]
  · simp only [hi, ↓reduceIte, publicRoles, advance_seedGenEcho, map_eq_bind_pure_comp]
    rfl

end EchoStages

section EchoLaw

open ThresholdLeanXmss.Dkg

variable (hash : Hash C (OracleComp (unifSpec + StreamWorld HashSpec C))) (D : Coalition C)
  (priv : SeedPriv C)
  (sharedOf sharedOf' : C.Party → Seed × (C.Term → Seed) × (C.Party → Seed) →
    OracleComp (unifSpec + StreamWorld HashSpec C) (List Seed))
  (h : ∀ i keys, LawEq (fun _ => True) (sharedOf i keys) (sharedOf' i keys))

include h in
private theorem inputRevealResult_lawEq (own : C.Party → Parts C) (ib rev : C.Party → Mail C E) (j : C.Party) :
    LawEq (fun _ => True) (inputRevealResult hash D priv sharedOf own ib rev j)
      (inputRevealResult hash D priv sharedOf' own ib rev j) := by
  unfold inputRevealResult
  split_ifs
  · exact LawEq.refl _ _
  · exact LawEq.refl _ _
  · refine LawEq.bind allGood (LawEq.refl _ _) fun opens => ?_
    split_ifs
    · exact LawEq.bind allGood (LawEq.refl _ _) fun keys => LawEq.bind_left (h j keys) _
    · exact LawEq.refl _ _

include h in
/-- The reveal and the echo rounds with two shared-key computations of one law have one law. -/
private theorem executeRounds_inputRevealSteps_lawEq (A : NetAdversary (StreamWorld HashSpec C) C E)
    (state : A.State) (own : C.Party → Parts C) (ib : C.Party → Mail C E) :
    LawEq (fun _ => True)
      (executeRounds publicRoles D A 2 state (inputRevealSteps hash D priv sharedOf own ib))
      (executeRounds publicRoles D A 2 state (inputRevealSteps hash D priv sharedOf' own ib)) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, executeRounds.eq_2, executeRounds.eq_2]
  simp only [inputRevealSteps_isDone]
  split_ifs with hc
  · simp only [inputRevealSteps_output]
    exact LawEq.refl _ _
  · rw [stepRound_eq, stepRound_eq]
    simp only [inputRevealSteps_outbox hash D priv sharedOf' sharedOf]
    simp only [bind_assoc, pure_bind]
    refine LawEq.bind allGood (LawEq.refl _ _) fun x => ?_
    simp only [resumeStep_inputRevealSteps]
    have hin : roundInbox D x.2 (inputRevealSteps hash D priv sharedOf' own ib) =
        roundInbox D x.2 (inputRevealSteps hash D priv sharedOf own ib) := by
      funext j k
      simp only [roundInbox, inputRevealSteps_delivered hash D priv sharedOf' sharedOf]
    rw [hin, ← sequenceFin_map_pi, ← sequenceFin_map_pi, bind_map_left, bind_map_left]
    exact LawEq.bind_left (LawEq.sequenceFin _ _ fun j =>
      inputRevealResult_lawEq hash D priv sharedOf sharedOf' h own ib _ j) _

include h in
/-- The three rounds with two shared-key computations of one law have one law. -/
private theorem executeRounds_inputCommitSteps_lawEq (A : NetAdversary (StreamWorld HashSpec C) C E)
    (state : A.State) (own : C.Party → Parts C) (cs : C.Party → List Seed) :
    LawEq (fun _ => True)
      (executeRounds publicRoles D A 3 state (inputCommitSteps hash D priv sharedOf own cs))
      (executeRounds publicRoles D A 3 state (inputCommitSteps hash D priv sharedOf' own cs)) := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, executeRounds.eq_2, executeRounds.eq_2]
  simp only [inputCommitSteps_isDone]
  split_ifs with hc
  · simp only [inputCommitSteps_output]
    exact LawEq.refl _ _
  · rw [stepRound_eq, stepRound_eq]
    simp only [inputCommitSteps_outbox hash D priv sharedOf' sharedOf]
    simp only [bind_assoc, pure_bind]
    refine LawEq.bind allGood (LawEq.refl _ _) fun x => ?_
    have hin : roundInbox D x.2 (inputCommitSteps hash D priv sharedOf' own cs) =
        roundInbox D x.2 (inputCommitSteps hash D priv sharedOf own cs) := by
      funext j k
      simp only [roundInbox, inputCommitSteps_delivered hash D priv sharedOf' sharedOf]
    rw [hin]
    simp only [resumeStep_inputCommitSteps, sequenceFin_pure, pure_bind]
    exact executeRounds_inputRevealSteps_lawEq hash D priv sharedOf sharedOf' h A x.1 own _

include h in
/-- **The seed phase with the echo on the inputs keeps its law** for two shared-key computations
of one law in each context. -/
private theorem phaseWith_seedGenEcho_lawEq (A : NetAdversary (StreamWorld HashSpec C) C E)
    (own : C.Party → Parts C) :
    LawEq (fun _ => True) (phaseWith hash D A fun i => seedGenEcho hash D priv sharedOf i (own i))
      (phaseWith hash D A fun i => seedGenEcho hash D priv sharedOf' i (own i)) := by
  unfold phaseWith executePhase
  simp only [startSteps_seedGenEcho, bind_map_left, bind_assoc]
  refine LawEq.bind allGood (LawEq.refl _ _) fun s => ?_
  refine LawEq.bind allGood (LawEq.refl _ _) fun cs => ?_
  exact LawEq.bind_left (executeRounds_inputCommitSteps_lawEq hash D priv sharedOf sharedOf' h
    A s own cs) _

/-- The shared keys of operator `i` with each hash call of the ideal seed generation, and with
`zeroSeed` in the place of the digest of each list with a hidden term. -/
def midShared {ι : Type} {hs : OracleSpec ι} (hash : Hash C (OracleComp (unifSpec + hs)))
    (D : Coalition C) (i : C.Party) (keys : Seed × (C.Term → Seed) × (C.Party → Seed)) :
    OracleComp (unifSpec + hs) (List Seed) :=
  C.parties.mapM fun j => if HiddenList D i j then
      hash.sharedKeys .seedGen ((sharedTerms i j).map keys.2.1) >>= fun _ => pure zeroSeed
    else hash.sharedKeys .seedGen ((sharedTerms i j).map keys.2.1)

private theorem map_pubSeeds_of_not_hiddenList {D : Coalition C} {i j : C.Party} (h : ¬ HiddenList D i j)
    (k : Seed × (C.Term → Seed) × (C.Party → Seed)) :
    (sharedTerms i j).map (pubSeeds D k) = (sharedTerms i j).map k.2.1 := by
  refine List.map_congr_left fun T hT => ?_
  have hk : KnownTo D.1 T := by
    by_contra hn
    exact h ⟨T, hT, hn⟩
  simp [pubSeeds, hk]

/-- The unused digests of lists with a hidden term do not affect the law of `midShared`. -/
private theorem midShared_lawEq (i : C.Party) (keys : Seed × (C.Term → Seed) × (C.Party → Seed)) :
    LawEq (fun _ => True) (midShared hash D i keys) (inputShared hash D i keys) := by
  unfold midShared inputShared
  refine LawEq.mapM _ _ C.parties fun j _ => ?_
  by_cases hj : HiddenList D i j
  · simp only [hj, ↓reduceIte]
    exact LawEq.drop _ _ _
  · simp only [hj, ↓reduceIte, map_pubSeeds_of_not_hiddenList hj]
    exact LawEq.refl _ _

end EchoLaw

section EchoCouple

open ThresholdLeanXmss.Dkg

variable {ι : Type} {hs : OracleSpec ι} (hash : Hash C (OracleComp (unifSpec + hs))) (D : Coalition C)
  (priv : SeedPriv C)

/-- The list `l` of shared keys of operator `i` with `zeroSeed` at each operator with a hidden
shared term. -/
private def zeroHidden (i : C.Party) (l : List Seed) : List Seed :=
  (C.parties.zip l).map fun p => if HiddenList D i p.1 then zeroSeed else p.2

private theorem mapM_map_zip {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type} (f : α → m β)
    (g : α → β → β) : ∀ l : List α,
    l.mapM (fun x => g x <$> f x) = (fun vs => (l.zip vs).map fun p => g p.1 p.2) <$> l.mapM f
  | [] => by simp
  | x :: l => by
    simp only [List.mapM_cons, mapM_map_zip f g l, map_bind, bind_map_left, map_pure,
      List.zip_cons_cons, List.map_cons]

private theorem midShared_eq (i : C.Party) (keys : Seed × (C.Term → Seed) × (C.Party → Seed)) :
    midShared hash D i keys = zeroHidden D i <$>
      C.parties.mapM fun j => hash.sharedKeys .seedGen ((sharedTerms i j).map keys.2.1) := by
  unfold midShared zeroHidden
  refine Eq.trans ?_ (mapM_map_zip (fun j => hash.sharedKeys .seedGen ((sharedTerms i j).map keys.2.1))
    (fun j v => if HiddenList D i j then zeroSeed else v) C.parties)
  congr 1
  funext j
  by_cases hj : HiddenList D i j
  · simp only [hj, ↓reduceIte, map_eq_bind_pure_comp, Function.comp_def]
  · simp only [hj, ↓reduceIte, id_map']

private theorem getD_zeroHidden (i j : C.Party) (l : List Seed) :
    (zeroHidden D i l).getD j.val zeroSeed =
      if HiddenList D i j then zeroSeed else l.getD j.val zeroSeed := by
  unfold zeroHidden
  have hj : C.parties[j.val]? = some j := by
    simp [Committee.parties]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.zip_eq_zipWith,
    List.getElem?_zipWith, hj]
  cases l[j.val]? <;> simp

/-- The reveal round with `midShared` is the reveal round of the ideal seed generation with
`zeroHidden` on its shared keys. -/
private theorem inputRevealResult_midShared (own : C.Party → Parts C) (ib rev : C.Party → Mail C E)
    (j : C.Party) :
    inputRevealResult hash D priv (midShared hash D) own ib rev j =
      Option.map (fun y => (y.1, zeroHidden D j y.2)) <$> revealResult hash D priv own ib rev j := by
  unfold inputRevealResult revealResult
  split_ifs
  · simp
  · simp
  · simp only [map_bind]
    refine bind_congr fun opens => ?_
    split_ifs
    · simp only [map_bind, midShared_eq, bind_map_left, map_pure, Option.map_some]
    · simp

private theorem advance_inputEcho (i : C.Party) (keys : Seed × (C.Term → Seed) × (C.Party → Seed))
    (shared : List Seed) (view : C.Party → Parts C) (received : Mail C E) :
    advance (exchangeResume (inputEcho (hs := hs) D i keys shared view) received) =
      if Aborts received then pure (.done none) else
        if ∀ j, j ≠ i → Msg.hashesOf (received j) = echoInputOf D i keys shared j then
          pure (.done (some (keysOf keys, view)))
        else pure (.done none) := by
  unfold exchangeResume Aborts
  split_ifs with ha hc
  · rfl
  · unfold inputEcho
    rw [advance_require_bind]
    split_ifs
    rfl
  · unfold inputEcho
    rw [advance_require_bind]
    split_ifs
    rfl

/-- The keys after the echo round with the echo on the inputs. -/
private def inputEchoResult (ys : C.Party → Option ((Seed × (C.Term → Seed) × (C.Party → Seed)) × List Seed))
    (j : C.Party) (inbox : Mail C E) : Option (Tsig.Keys C) :=
  match ys j with
  | none => none
  | some y => if j ∈ D.1 then none else if Aborts inbox then none else
      if ∀ k, k ≠ j → Msg.hashesOf (inbox k) = echoInputOf D j y.1 y.2 k then some (keysOf y.1)
      else none

private theorem resumeStep_inputEchoStep (views : C.Party → C.Party → Parts C)
    (ys : C.Party → Option ((Seed × (C.Term → Seed) × (C.Party → Seed)) × List Seed)) (j : C.Party)
    (inbox : Mail C E) :
    (fun s => s.output.map Prod.fst) <$>
      resumeStep (publicRoles (hs := hs)) D j inbox (inputEchoStep D (views j) (ys j) j) =
      pure (inputEchoResult D ys j inbox) := by
  unfold inputEchoStep inputEchoResult
  cases ys j with
  | none => rfl
  | some y =>
    simp only [resumeStep]
    by_cases hj : j ∈ D.1
    · simp [hj, Step.output]
    · simp only [hj, ↓reduceIte, publicRoles, advance_inputEcho]
      split_ifs <;> simp [Step.output]

private theorem sequenceFin_inputEchoStep {σ : Type} (views : C.Party → C.Party → Parts C)
    (ys : C.Party → Option ((Seed × (C.Term → Seed) × (C.Party → Seed)) × List Seed))
    (inboxes : C.Party → Mail C E) (st : σ) :
    (OverPermutation.sequenceFin (fun j => resumeStep (publicRoles (hs := hs)) D j (inboxes j)
        (inputEchoStep D (views j) (ys j) j)) >>= fun a =>
      (pure (projOut (st, fun i => (a i).output)) : OracleComp (unifSpec + hs) _)) =
      pure (st, fun j => inputEchoResult D ys j (inboxes j)) := by
  have hg : ∀ a : C.Party → Step hs C E RealSpec (Tsig.Keys C × (C.Party → Parts C)),
      projOut (st, fun i => (a i).output) =
        (fun v => (st, v)) ((fun t => t.output.map Prod.fst) ∘ a) := fun _ => rfl
  simp only [hg]
  rw [bind_pure_comp, ← Functor.map_map, sequenceFin_map_comp]
  simp only [resumeStep_inputEchoStep, sequenceFin_pure, map_pure]

/-- Two operators share the same hidden terms in either order. -/
theorem hiddenList_comm (i j : C.Party) : HiddenList D i j ↔ HiddenList D j i := by
  unfold HiddenList
  rw [sharedTerms_comm]

/-- A corrupt operator holds each term that it shares. -/
private theorem not_hiddenList_of_mem {i j : C.Party} (hj : j ∈ D.1) : ¬ HiddenList D i j := by
  rintro ⟨T, hT, hn⟩
  have hT' := (List.mem_filter.1 hT).2
  exact hn ⟨j, hj, (of_decide_eq_true hT').2⟩

private theorem echoOf_zeroHidden_of_not {i j : C.Party} (h : ¬ HiddenList D i j)
    (k : Seed × (C.Term → Seed) × (C.Party → Seed)) (l : List Seed) :
    echoOf .seedGen k (zeroHidden D i l) j = echoOf .seedGen k l j := by
  unfold echoOf
  rw [getD_zeroHidden]
  simp only [h, ↓reduceIte]

private theorem echoInputOf_zeroHidden (i : C.Party) (k : Seed × (C.Term → Seed) × (C.Party → Seed))
    (l : List Seed) (j : C.Party) :
    echoInputOf D i k (zeroHidden D i l) j = echoInputOf D i k l j := by
  unfold echoInputOf
  split_ifs with h
  · rfl
  · exact echoOf_zeroHidden_of_not D h k l

private theorem echoInputOf_of_not_hiddenList {i j : C.Party} (h : ¬ HiddenList D i j)
    (k : Seed × (C.Term → Seed) × (C.Party → Seed)) (l : List Seed) :
    echoInputOf D i k l j = echoOf .seedGen k l j := by
  simp [echoInputOf, h]

/-- The reveal results with `zeroHidden` on the shared keys. -/
private def zeroHiddenAll (ys : C.Party → Option ((Seed × (C.Term → Seed) × (C.Party → Seed)) × List Seed))
    (j : C.Party) : Option ((Seed × (C.Term → Seed) × (C.Party → Seed)) × List Seed) :=
  (ys j).map fun y => (y.1, zeroHidden D j y.2)

/-- **A mismatch of the echoes**. Two honest operators with a hidden shared term, whose reveal
results `ys` make the comparison of the echoes on the digests and the comparison of the
echoes on the inputs disagree. -/
def EchoMismatch (ys : C.Party → Option ((Seed × (C.Term → Seed) × (C.Party → Seed)) × List Seed)) :
    Prop :=
  ∃ j k yj yk, j ∉ D.1 ∧ k ∉ D.1 ∧ k ≠ j ∧ ys j = some yj ∧ ys k = some yk ∧ HiddenList D k j ∧
    ¬ (echoOf .seedGen yk.1 yk.2 j = echoOf .seedGen yj.1 yj.2 k ↔
      echoInputOf D k yk.1 yk.2 j = echoInputOf D j yj.1 yj.2 k)

private theorem isAbort_echoInbox (sent : C.Party → C.Party → Option (Msg E)) (views : C.Party → C.Party → Parts C)
    (ys : C.Party → Option ((Seed × (C.Term → Seed) × (C.Party → Seed)) × List Seed)) (j k : C.Party) :
    Msg.isAbort (roundInbox D sent (echoSteps (hs := hs) views ys) j k) =
      Msg.isAbort (roundInbox D sent (fun j => inputEchoStep (hs := hs) D (views j)
        (zeroHiddenAll D ys j) j) j k) := by
  unfold roundInbox echoSteps echoStep inputEchoStep zeroHiddenAll
  dsimp only
  split_ifs
  · rfl
  · cases ys k with
    | none => rfl
    | some y =>
      simp only [Option.map_some, Step.delivered, echoOut, inputOut]
      split_ifs <;> rfl

/-- Without an echo mismatch, digest comparisons and input comparisons give the same keys after
the echo round. -/
private theorem echoResult_eq_inputEchoResult (sent : C.Party → C.Party → Option (Msg E))
    (views : C.Party → C.Party → Parts C)
    (ys : C.Party → Option ((Seed × (C.Term → Seed) × (C.Party → Seed)) × List Seed))
    (h : ¬ EchoMismatch D ys) (j : C.Party) :
    echoResult D ys j (roundInbox D sent (echoSteps (hs := hs) views ys) j) =
      inputEchoResult D (zeroHiddenAll D ys) j
        (roundInbox D sent (fun j => inputEchoStep (hs := hs) D (views j) (zeroHiddenAll D ys j) j) j) := by
  set IE := roundInbox D sent (echoSteps (hs := hs) views ys) j
  set IM := roundInbox D sent (fun j => inputEchoStep (hs := hs) D (views j) (zeroHiddenAll D ys j) j) j
  have hab : Aborts IE ↔ Aborts IM := by
    unfold Aborts
    rw [show (fun k => Msg.isAbort (IE k)) = fun k => Msg.isAbort (IM k) from
      funext fun k => isAbort_echoInbox D sent views ys j k]
  unfold echoResult inputEchoResult
  cases hy : ys j with
  | none => simp [zeroHiddenAll, hy]
  | some yj =>
    simp only [zeroHiddenAll, hy, Option.map_some]
    by_cases hjD : j ∈ D.1
    · simp [hjD]
    by_cases ha : Aborts IE
    · simp [hjD, ha, hab.1 ha]
    have ha' : ¬ Aborts IM := fun h' => ha (hab.2 h')
    simp only [hjD, ha, ha', ↓reduceIte]
    have hlive : ∀ k, k ∉ D.1 → ys k ≠ none := by
      intro k hk hn
      apply ha
      unfold Aborts
      refine List.any_eq_true.2 ⟨k, List.mem_finRange k, ?_⟩
      simp only [IE, roundInbox, hk, ↓reduceIte, echoSteps, echoStep, hn, Step.delivered]
      rfl
    have hk : ∀ k, k ≠ j → (Msg.hashesOf (IE k) = echoOf .seedGen yj.1 yj.2 k ↔
        Msg.hashesOf (IM k) = echoInputOf D j yj.1 (zeroHidden D j yj.2) k) := by
      intro k hkj
      rw [echoInputOf_zeroHidden]
      by_cases hkD : k ∈ D.1
      · have e1 : IE k = IM k := by simp only [IE, IM, roundInbox, hkD, ↓reduceIte]
        rw [e1, echoInputOf_of_not_hiddenList D (not_hiddenList_of_mem D hkD)]
      · obtain ⟨yk, hyk⟩ := Option.ne_none_iff_exists'.1 (hlive k hkD)
        have eE : Msg.hashesOf (IE k) = echoOf .seedGen yk.1 yk.2 j := by
          simp only [IE, roundInbox, hkD, ↓reduceIte, echoSteps, echoStep, hyk, Step.delivered,
            echoOut, Ne.symm hkj, Msg.hashesOf]
        have eM : Msg.hashesOf (IM k) = echoInputOf D k yk.1 yk.2 j := by
          simp only [IM, roundInbox, hkD, ↓reduceIte, inputEchoStep, zeroHiddenAll, hyk,
            Option.map_some, Step.delivered, inputOut, Ne.symm hkj, Msg.hashesOf,
            echoInputOf_zeroHidden]
        rw [eE, eM]
        by_cases hh : HiddenList D k j
        · by_contra hne
          exact h ⟨j, k, yj, yk, hjD, hkD, hkj, hy, hyk, hh, hne⟩
        · have hh' : ¬ HiddenList D j k := fun h' => hh ((hiddenList_comm D j k).1 h')
          rw [echoInputOf_of_not_hiddenList D hh, echoInputOf_of_not_hiddenList D hh']
    have hall : (∀ k, k ≠ j → Msg.hashesOf (IE k) = echoOf .seedGen yj.1 yj.2 k) ↔
        ∀ k, k ≠ j → Msg.hashesOf (IM k) = echoInputOf D j yj.1 (zeroHidden D j yj.2) k :=
      forall_congr' fun k => imp_congr_right fun hkj => hk k hkj
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hall.1 h1) h2
    · exact absurd (hall.2 h2) h1
    · rfl

/-- Without an echo mismatch, the run using digest comparisons agrees with the run using input
comparisons. -/
private theorem executeRounds_echoSteps_eq_input (A : NetAdversary hs C E) (state : A.State)
    (views : C.Party → C.Party → Parts C)
    (ys : C.Party → Option ((Seed × (C.Term → Seed) × (C.Party → Seed)) × List Seed))
    (h : ¬ EchoMismatch D ys) :
    projOut <$> executeRounds publicRoles D A 1 state (echoSteps (hs := hs) views ys) =
      projOut <$> executeRounds publicRoles D A 1 state
        (fun j => inputEchoStep (hs := hs) D (views j) (zeroHiddenAll D ys j) j) := by
  have hdone : ∀ i, (inputEchoStep (hs := hs) (E := E) D (views i) (zeroHiddenAll D ys i) i).isDone ↔
      ys i = none := by
    intro i
    unfold inputEchoStep zeroHiddenAll
    cases ys i <;> simp [Step.isDone]
  have hout : ∀ i, (inputEchoStep (hs := hs) (E := E) D (views i) (zeroHiddenAll D ys i) i).output =
      none := by
    intro i
    unfold inputEchoStep
    cases zeroHiddenAll D ys i <;> rfl
  simp only [executeRounds, echoSteps_isDone, hdone]
  split_ifs with hc
  · simp only [map_pure, projOut, echoSteps_output, hout]
  · rw [stepRound_eq, stepRound_eq]
    have hadv : (fun c i => if c ∈ D.1 ∧ i ∉ D.1 then
        (echoSteps (hs := hs) (E := E) views ys i).outbox c else none) =
        fun c i => if c ∈ D.1 ∧ i ∉ D.1 then
          (inputEchoStep (hs := hs) (E := E) D (views i) (zeroHiddenAll D ys i) i).outbox c else none := by
      funext c i
      split_ifs with hci
      · have hne : c ≠ i := fun e => hci.2 (e ▸ hci.1)
        unfold echoSteps echoStep inputEchoStep zeroHiddenAll
        cases ys i with
        | none => rfl
        | some y =>
          simp only [Option.map_some, Step.outbox, echoOut, inputOut, hne, ↓reduceIte,
            echoInputOf_of_not_hiddenList D (not_hiddenList_of_mem D hci.1),
            echoOf_zeroHidden_of_not D (not_hiddenList_of_mem D hci.1)]
      · rfl
    rw [hadv]
    simp only [bind_assoc, pure_bind, map_bind]
    refine bind_congr fun x => ?_
    simp only [map_pure]
    rw [sequenceFin_echoSteps, sequenceFin_inputEchoStep]
    congr 2
    funext j
    exact echoResult_eq_inputEchoResult D x.2 views ys h j

end EchoCouple

section CloseBy

/-- **Close until a bad event**. From each world and for each continuation, the acceptance of
the two computations differs by at most the probability of `bad`. -/
private def CloseBy {α : Type} (oa ob : OracleComp (unifSpec + StreamWorld HashSpec C) α)
    (bad : OracleComp (unifSpec + StreamWorld HashSpec C) Bool) : Prop :=
  ∀ (k : α → OracleComp (unifSpec + StreamWorld HashSpec C) Bool) (w : World HashSpec C),
    |(Pr{let b ← law (oa >>= k) w}[b = true]).toReal -
      (Pr{let b ← law (ob >>= k) w}[b = true]).toReal| ≤ (Pr{let b ← law bad w}[b = true]).toReal

private theorem CloseBy.of_eq {α : Type} {oa ob : OracleComp (unifSpec + StreamWorld HashSpec C) α}
    (h : oa = ob) (bad : OracleComp (unifSpec + StreamWorld HashSpec C) Bool) : CloseBy oa ob bad := by
  intro k w
  rw [h, sub_self, abs_zero]
  exact ENNReal.toReal_nonneg

private theorem CloseBy.bind {α β : Type} (pre : OracleComp (unifSpec + StreamWorld HashSpec C) α)
    {f g : α → OracleComp (unifSpec + StreamWorld HashSpec C) β}
    {bad : α → OracleComp (unifSpec + StreamWorld HashSpec C) Bool}
    (h : ∀ a, CloseBy (f a) (g a) (bad a)) : CloseBy (pre >>= f) (pre >>= g) (pre >>= bad) := by
  intro k w
  rw [bind_assoc, bind_assoc, law_bind', law_bind', law_bind']
  exact abs_prEvent_bind_sub_le _ _ _ _ fun p => h p.1 k p.2

private theorem CloseBy.bind_left {α β : Type} {oa ob : OracleComp (unifSpec + StreamWorld HashSpec C) α}
    {bad : OracleComp (unifSpec + StreamWorld HashSpec C) Bool} (h : CloseBy oa ob bad)
    (f : α → OracleComp (unifSpec + StreamWorld HashSpec C) β) :
    CloseBy (oa >>= f) (ob >>= f) bad := by
  intro k w
  rw [bind_assoc, bind_assoc]
  exact h _ w

/-- Two computations that are equal unless `B` are close until the event `B`. -/
private theorem CloseBy.of_imp {α : Type} {oa ob : OracleComp (unifSpec + StreamWorld HashSpec C) α}
    (B : Prop) (h : ¬ B → oa = ob) : CloseBy oa ob (pure (decide B)) := by
  intro k w
  by_cases hB : B
  · have one : Pr{let b ← (pure (decide B) : ProbComp Bool)}[b = true] = 1 := by
      simp [hB]
    rw [law_pure, one, ENNReal.toReal_one]
    exact abs_toReal_prEvent_sub_le_one _ _ _ _
  · exact CloseBy.of_eq (h hB) _ k w

end CloseBy

section EchoBad

open ThresholdLeanXmss.Dkg

variable (hash : Hash C (OracleComp (unifSpec + StreamWorld HashSpec C))) (D : Coalition C)
  (priv : SeedPriv C)

/-- The echo mismatch event from the start of the reveal round to its result. -/
def revealMismatch (A : NetAdversary (StreamWorld HashSpec C) C E) (state : A.State)
    (own : C.Party → Parts C) (ib : C.Party → Mail C E) :
    OracleComp (unifSpec + StreamWorld HashSpec C) Bool :=
  if ∀ i, i ∉ D.1 → i ∈ D.1 ∨ Aborts (ib i) then pure false else
    A.round state (fun c i => if c ∈ D.1 ∧ i ∉ D.1 then
      (revealSteps hash D priv own ib i).outbox c else none) >>= fun x =>
    OverPermutation.sequenceFin (revealResult hash D priv own ib
      (roundInbox D x.2 (revealSteps hash D priv own ib))) >>= fun ys =>
    pure (decide (EchoMismatch D ys))

/-- The echo mismatch event from the start of the commit round to the result of the reveal
round. -/
def commitMismatch (A : NetAdversary (StreamWorld HashSpec C) C E) (state : A.State)
    (own : C.Party → Parts C) (cs : C.Party → List Seed) :
    OracleComp (unifSpec + StreamWorld HashSpec C) Bool :=
  if ∀ i, i ∉ D.1 → i ∈ D.1 then pure false else
    A.round state (fun c i => if c ∈ D.1 ∧ i ∉ D.1 then
      (commitSteps hash D priv own cs i).outbox c else none) >>= fun x =>
    revealMismatch hash D priv A x.1 own (roundInbox D x.2 (commitSteps hash D priv own cs))

private theorem executeRounds_reveal_closeBy (A : NetAdversary (StreamWorld HashSpec C) C E)
    (state : A.State) (own : C.Party → Parts C) (ib : C.Party → Mail C E) :
    CloseBy (projOut <$> executeRounds publicRoles D A 2 state (revealSteps hash D priv own ib))
      (projOut <$> executeRounds publicRoles D A 2 state
        (inputRevealSteps hash D priv (midShared hash D) own ib))
      (revealMismatch hash D priv A state own ib) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, executeRounds.eq_2, executeRounds.eq_2]
  simp only [revealSteps_isDone, inputRevealSteps_isDone]
  unfold revealMismatch
  split_ifs with hc
  · simp only [map_pure, projOut, revealSteps_output, inputRevealSteps_output]
    exact CloseBy.of_eq rfl _
  · rw [stepRound_eq, stepRound_eq]
    have hout : ∀ c i, (inputRevealSteps hash D priv (midShared hash D) own ib i).outbox c =
        (revealSteps hash D priv own ib i).outbox c := by
      intro c i
      unfold inputRevealSteps revealSteps
      split_ifs <;> rfl
    have hin : ∀ sent : C.Party → C.Party → Option (Msg E),
        roundInbox D sent (inputRevealSteps hash D priv (midShared hash D) own ib) =
          roundInbox D sent (revealSteps hash D priv own ib) := by
      intro sent
      funext j k
      unfold roundInbox inputRevealSteps revealSteps
      split_ifs <;> rfl
    have hadv : ∀ {β : Type} (oa : OracleComp (unifSpec + StreamWorld HashSpec C) β),
        (publicRoles (hs := StreamWorld HashSpec C)).adversary oa = oa := fun _ => rfl
    simp only [hout, hadv, bind_assoc, pure_bind, map_bind]
    refine CloseBy.bind _ fun x => ?_
    simp only [resumeStep_inputRevealSteps, resumeStep_revealSteps]
    simp only [hin, inputRevealResult_midShared, Functor.map_map]
    rw [← sequenceFin_map_pi, ← sequenceFin_map_pi, bind_map_left, bind_map_left]
    refine CloseBy.bind _ fun ys => ?_
    exact CloseBy.of_imp _ fun h => executeRounds_echoSteps_eq_input D A x.1 _ ys h

private theorem executeRounds_commit_closeBy (A : NetAdversary (StreamWorld HashSpec C) C E)
    (state : A.State) (own : C.Party → Parts C) (cs : C.Party → List Seed) :
    CloseBy (projOut <$> executeRounds publicRoles D A 3 state (commitSteps hash D priv own cs))
      (projOut <$> executeRounds publicRoles D A 3 state
        (inputCommitSteps hash D priv (midShared hash D) own cs))
      (commitMismatch hash D priv A state own cs) := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, executeRounds.eq_2, executeRounds.eq_2]
  simp only [commitSteps_isDone, inputCommitSteps_isDone]
  unfold commitMismatch
  split_ifs with hc
  · simp only [map_pure, projOut, commitSteps_output, inputCommitSteps_output]
    exact CloseBy.of_eq rfl _
  · rw [stepRound_eq, stepRound_eq]
    have hout : ∀ c i, (inputCommitSteps (E := E) hash D priv (midShared hash D) own cs i).outbox c =
        (commitSteps (E := E) hash D priv own cs i).outbox c := by
      intro c i
      unfold inputCommitSteps commitSteps
      split_ifs <;> rfl
    have hin : ∀ sent : C.Party → C.Party → Option (Msg E),
        roundInbox D sent (inputCommitSteps hash D priv (midShared hash D) own cs) =
          roundInbox D sent (commitSteps hash D priv own cs) := by
      intro sent
      funext j k
      unfold roundInbox inputCommitSteps commitSteps
      split_ifs <;> rfl
    have hadv : ∀ {β : Type} (oa : OracleComp (unifSpec + StreamWorld HashSpec C) β),
        (publicRoles (hs := StreamWorld HashSpec C)).adversary oa = oa := fun _ => rfl
    simp only [hout, hadv, bind_assoc, pure_bind, map_bind]
    refine CloseBy.bind _ fun x => ?_
    rw [hin]
    simp only [resumeStep_commitSteps, resumeStep_inputCommitSteps, sequenceFin_pure, pure_bind]
    exact executeRounds_reveal_closeBy hash D priv A x.1 own _

end EchoBad

/-- **Echo phase with input comparisons**. Honest operators make the shared-key calls of
`echoPhase` and compare the echoes as in `inputPhase`. -/
def midPhase (D : Coalition C) (net : NetAdversary HashSpec C E) (own : C.Party → Parts C)
    (c : C.Party → C.Party → Seed) (t : C.Term → Seed) :
    OracleComp (unifSpec + StreamWorld HashSpec C)
      (net.State × (C.Party → Option (Tsig.Keys C)) × Bool) :=
  Prod.fst <$> phaseWith (hiddenHash (romHash C aes) D) D (liftNet net) fun i =>
    seedGenEcho (hiddenHash (romHash C aes) D) D ⟨c, t, fun _ => zeroSeed⟩
      (midShared (hiddenHash (romHash C aes) D) D) i (own i)

/-- `midPhase` and `inputPhase` have one law in each context. -/
private theorem midPhase_lawEq (D : Coalition C) (net : NetAdversary HashSpec C E)
    (own : C.Party → Parts C) (c : C.Party → C.Party → Seed) (t : C.Term → Seed) :
    LawEq (fun _ => True) (midPhase aes D net own c t) (inputPhase aes D net own c t) := by
  unfold midPhase inputPhase seedGenInput
  exact LawEq.map (phaseWith_seedGenEcho_lawEq _ D _ _ _
    (midShared_lawEq (hiddenHash (romHash C aes) D) D) (liftNet net) own) _

variable (C) (E) in
/-- **Input comparison with all hash calls**. Under the network query budgets, `echoPhase` and
`midPhase` differ in acceptance by at most `echoInputError`, even if the continuation reads
the draws. -/
def SeedPhaseEchoMid : Prop :=
  ∀ (D : Coalition C) (net : NetAdversary HashSpec C E) (start step : ℕ),
    IsQueryBoundP net.start (IsNetHash HashSpec) start →
    (∀ state sent, IsQueryBoundP (net.round state sent) (IsNetHash HashSpec) step) →
    ∀ k : (C.Party → Parts C) → (C.Party → C.Party → Seed) → (C.Term → Seed) → (C.Pair → Seed) →
        net.State × (C.Party → Option (Tsig.Keys C)) × Bool →
          OracleComp (unifSpec + StreamWorld HashSpec C) Bool,
      |streamAccepts (baseCache Th) (drawIdeal fun own c t pr =>
          echoPhase aes D net own c t >>= k own c t pr) -
        streamAccepts (baseCache Th) (drawIdeal fun own c t pr =>
          midPhase aes D net own c t >>= k own c t pr)| ≤
        echoInputError C (start + (setupRounds + 1) * step)

/-- `SeedPhaseEchoInput` from the step to the echo on the inputs with each hash call. -/
theorem seedPhaseEchoInput_of_mid (mid : SeedPhaseEchoMid C E aes Th) :
    SeedPhaseEchoInput C E aes Th := by
  intro D net start step hstart hstep k
  have law : LawEq (fun _ => True)
      (drawIdeal fun own c t pr => midPhase aes D net own c t >>= k own c t pr)
      (drawIdeal fun own c t pr => inputPhase aes D net own c t >>= k own c t pr) := by
    unfold drawIdeal
    refine LawEq.bind allGood (LawEq.refl _ _) fun own => ?_
    refine LawEq.bind allGood (LawEq.refl _ _) fun c => ?_
    refine LawEq.bind allGood (LawEq.refl _ _) fun t => ?_
    refine LawEq.bind allGood (LawEq.refl _ _) fun pr => ?_
    exact LawEq.bind_left (midPhase_lawEq aes D net own c t) _
  have e := law Bool pure (baseCache Th, ∅) (· = true) trivial
  rw [bind_pure, bind_pure] at e
  have eq : streamAccepts (baseCache Th)
      (drawIdeal fun own c t pr => midPhase aes D net own c t >>= k own c t pr) =
      streamAccepts (baseCache Th)
        (drawIdeal fun own c t pr => inputPhase aes D net own c t >>= k own c t pr) := by
    rw [streamAccepts_eq_world, streamAccepts_eq_world]
    exact congrArg ENNReal.toReal e
  rw [← eq]
  exact mid D net start step hstart hstep k

/-- The vote of a seed phase on the keys of its result. -/
def voteResult {ι : Type} {hs : OracleSpec ι} (hash : Hash C (OracleComp (unifSpec + hs)))
    (D : Coalition C) (A : NetAdversary hs C E) (p : A.State × (C.Party → Option (Tsig.Keys C))) :
    OracleComp (unifSpec + hs) (A.State × (C.Party → Option (Tsig.Keys C)) × Bool) :=
  voteRound publicRoles D A p.1 (fun i => (p.2 i).map fun k => hash.voteSeed k.publicParam) >>=
    fun q => pure (q.1, p.2, q.2)

/-- A seed phase without its ghost views is its rounds without the views and then the vote. -/
theorem fst_phaseWith {ι : Type} {hs : OracleSpec ι} (hash : Hash C (OracleComp (unifSpec + hs)))
    (D : Coalition C) (A : NetAdversary hs C E)
    (program : C.Party → PartyM hs C E RealSpec (Tsig.Keys C × (C.Party → Parts C))) :
    Prod.fst <$> phaseWith hash D A program = A.start >>= fun s =>
      (projOut <$> executePhase publicRoles D A setupRounds s program) >>= voteResult hash D A := by
  unfold phaseWith voteResult
  simp only [map_bind, bind_map_left]
  refine bind_congr fun s => bind_congr fun r => ?_
  obtain ⟨st, out⟩ := r
  simp only [projOut, map_pure]

/-- **The mismatch run**. The ideal seed phase with the commitment values `c` and the term
values `t` until the end of the reveal round, with the event `EchoMismatch` on the reveal
results. -/
def echoBadRun (D : Coalition C) (net : NetAdversary HashSpec C E) (own : C.Party → Parts C)
    (c : C.Party → C.Party → Seed) (t : C.Term → Seed) :
    OracleComp (unifSpec + StreamWorld HashSpec C) Bool :=
  (liftNet net).start >>= fun s =>
    OverPermutation.sequenceFin (fun i => if i ∈ D.1 then pure [] else
      idealCommitments (hiddenHash (romHash C aes) D) D ⟨c, t, fun _ => zeroSeed⟩ i (own i)) >>= fun cs =>
    commitMismatch (hiddenHash (romHash C aes) D) D ⟨c, t, fun _ => zeroSeed⟩ (liftNet net) s own cs

/-- The ideal seed phase and the seed phase with the echo on the inputs and each hash call are
close until a mismatch of the echoes. -/
private theorem phaseWith_closeBy (hash : Hash C (OracleComp (unifSpec + StreamWorld HashSpec C)))
    (D : Coalition C) (priv : SeedPriv C) (A : NetAdversary (StreamWorld HashSpec C) C E)
    (own : C.Party → Parts C) :
    CloseBy (Prod.fst <$> phaseWith hash D A fun i => seedGenIdeal hash D priv i (own i))
      (Prod.fst <$> phaseWith hash D A fun i => seedGenEcho hash D priv (midShared hash D) i (own i))
      (A.start >>= fun s => OverPermutation.sequenceFin (fun i => if i ∈ D.1 then pure [] else
        idealCommitments hash D priv i (own i)) >>= fun cs => commitMismatch hash D priv A s own cs) := by
  rw [fst_phaseWith, fst_phaseWith]
  unfold executePhase
  simp only [startSteps_seedGenIdeal, startSteps_seedGenEcho, bind_map_left, map_bind, bind_assoc]
  refine CloseBy.bind _ fun s => ?_
  refine CloseBy.bind _ fun cs => ?_
  have h := (executeRounds_commit_closeBy hash D priv A s own cs).bind_left (voteResult hash D A)
  rw [bind_map_left, bind_map_left] at h
  exact h

/-- `echoPhase` and `midPhase` are close until a mismatch of the echoes. -/
private theorem echoPhase_closeBy (D : Coalition C) (net : NetAdversary HashSpec C E)
    (own : C.Party → Parts C) (c : C.Party → C.Party → Seed) (t : C.Term → Seed) :
    CloseBy (echoPhase aes D net own c t) (midPhase aes D net own c t) (echoBadRun aes D net own c t) := by
  unfold echoPhase midPhase echoBadRun
  rw [seedPhaseIdealWith_eq_phaseWith]
  exact phaseWith_closeBy (hiddenHash (romHash C aes) D) D ⟨c, t, fun _ => zeroSeed⟩ (liftNet net) own

variable (C) (E) in
/-- **Echo mismatch bound**. Under the network query budgets, a mismatch has probability at
most `echoInputError`. -/
def SeedPhaseEchoBad : Prop :=
  ∀ (D : Coalition C) (net : NetAdversary HashSpec C E) (start step : ℕ),
    IsQueryBoundP net.start (IsNetHash HashSpec) start →
    (∀ state sent, IsQueryBoundP (net.round state sent) (IsNetHash HashSpec) step) →
      streamAccepts (baseCache Th) (drawIdeal fun own c t (_ : C.Pair → Seed) =>
          echoBadRun aes D net own c t) ≤
        echoInputError C (start + (setupRounds + 1) * step)

/-- `SeedPhaseEchoMid` from the bound on a mismatch of the echoes. -/
theorem seedPhaseEchoMid_of_bad (bad : SeedPhaseEchoBad C E aes Th) : SeedPhaseEchoMid C E aes Th := by
  intro D net start step hstart hstep k
  have hc : CloseBy (drawIdeal fun own c t pr => echoPhase aes D net own c t >>= k own c t pr)
      (drawIdeal fun own c t pr => midPhase aes D net own c t >>= k own c t pr)
      (drawIdeal fun own c t (_ : C.Pair → Seed) => echoBadRun aes D net own c t) := by
    unfold drawIdeal
    refine CloseBy.bind _ fun own => CloseBy.bind _ fun c => CloseBy.bind _ fun t =>
      CloseBy.bind _ fun pr => ?_
    exact CloseBy.bind_left (echoPhase_closeBy aes D net own c t) _
  have h := hc pure (baseCache Th, ∅)
  rw [bind_pure, bind_pure] at h
  rw [streamAccepts_eq_world, streamAccepts_eq_world]
  have hb := bad D net start step hstart hstep
  rw [streamAccepts_eq_world] at hb
  exact le_trans h hb

end ThresholdLeanXmss.Dkg.SeedGeneration
