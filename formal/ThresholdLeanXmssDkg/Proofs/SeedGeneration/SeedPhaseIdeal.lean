module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.SeedPhaseEager

/-!
# The ideal seed phase

The seed phase where each honest call at a hidden cell gives a value of a table drawn first.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.SeedGeneration

open ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} {κ : Type} {G : OracleSpec κ}

/-- **Private values** for ideal seed generation. The table gives a value for each commitment
between honest operators, each term and each pair. -/
structure SeedPriv (C : Committee) where
  commit : C.Party → C.Party → Seed
  term : C.Term → Seed
  pair : C.Pair → Seed

/-- The commitments of operator `i` as its outbox. -/
def commitOut (i : C.Party) (commitments : List Seed) : Mail C E :=
  fun j => if j = i then none else some (.hashes [commitments.getD j.val zeroSeed])

/-- The reveals of operator `i` as its outbox. -/
def revealOut (i : C.Party) (own : Parts C) : Mail C E :=
  fun j => if j = i then none else some (.hashes (revealTo .seedGen own i j))

/-- The echoes of operator `i` as its outbox. -/
def echoOut (i : C.Party) (keys : Seed × (C.Term → Seed) × (C.Party → Seed)) (shared : List Seed) :
    Mail C E :=
  fun j => if j = i then none else some (.hashes (echoOf .seedGen keys shared j))

section Programs

variable (hash : Hash C (OracleComp (unifSpec + hs))) (D : Coalition C) (priv : SeedPriv C)

/-- `deriveKeys` of the seed generation with the private value at each hidden term and at each
pair of two honest operators. -/
def deriveKeysIdeal (i : C.Party) (view : C.Party → Parts C) :
    OracleComp (unifSpec + hs) (Seed × (C.Term → Seed) × (C.Party → Seed)) := do
  let parameter ← hash.derive .seedGen .parameter (C.parties.map fun j => (view j).parameter)
  let term ← C.terms.mapM fun T => if i ∈ C.holders T then
      (if KnownTo D.1 T then
        hash.derive .seedGen .term ((C.parties.filter (· ∈ C.holders T)).map fun j => (view j).term T)
      else pure (priv.term T))
    else pure zeroSeed
  let pair ← C.parties.mapM fun j => if h : j = i then pure zeroSeed else
    (if j ∈ D.1 then
      hash.derive .seedGen .pair [(view (C.pairOf i j (Ne.symm h)).1.1).pair (C.pairOf i j (Ne.symm h)).1.2,
        (view (C.pairOf i j (Ne.symm h)).1.2).pair (C.pairOf i j (Ne.symm h)).1.1]
    else pure (priv.pair (C.pairOf i j (Ne.symm h))))
  pure (parameter, fun T => term.getD (C.terms.idxOf T) zeroSeed, fun j => pair.getD j.val zeroSeed)

/-- The commitments of operator `i`, with the private value for each honest receiver. -/
def idealCommitments (i : C.Party) (own : Parts C) : OracleComp (unifSpec + hs) (List Seed) :=
  C.parties.mapM fun j => if j ∉ D.1 then pure (priv.commit i j) else
    hash.commit .seedGen i j (revealTo .seedGen own i j)

/-- The openings that operator `i` checks, with the private value for each honest sender. -/
def idealOpens (i : C.Party) (revealed : Mail C E) : OracleComp (unifSpec + hs) (List Seed) :=
  C.parties.mapM fun j => if j ∉ D.1 ∧ j ≠ i then pure (priv.commit j i) else
    hash.commit .seedGen j i (Msg.hashesOf (revealed j))

/-- The operator checks the echoes in the last round of ideal seed generation. -/
def idealEcho (i : C.Party) (keys : Seed × (C.Term → Seed) × (C.Party → Seed)) (shared : List Seed)
    (view : C.Party → Parts C) (received : Mail C E) :
    PartyM hs C E G (Tsig.Keys C × (C.Party → Parts C)) := do
  require (∀ j, j ≠ i → Msg.hashesOf (received j) = echoOf .seedGen keys shared j)
  pure (keysOf keys, view)

/-- The ideal seed generation after the reveal round. -/
def idealReveal (i : C.Party) (own : Parts C) (committed revealed : Mail C E) :
    PartyM hs C E G (Tsig.Keys C × (C.Party → Parts C)) := do
  let opens ← localStep (idealOpens hash D priv i revealed)
  require (∀ j, j ≠ i → (Msg.hashesOf (revealed j)).length = (revealTo .seedGen own j i).length ∧
    [opens.getD j.val zeroSeed] = Msg.hashesOf (committed j))
  let keys ← localStep (deriveKeysIdeal hash D priv i (viewOf i own revealed))
  let shared ← localStep (C.parties.mapM fun j => hash.sharedKeys .seedGen
      ((sharedTerms i j).map keys.2.1))
  let received ← exchange (echoOut i keys shared)
  idealEcho i keys shared (viewOf i own revealed) received

/-- The ideal seed generation after the commit round. -/
def idealCommit (i : C.Party) (own : Parts C) (committed : Mail C E) :
    PartyM hs C E G (Tsig.Keys C × (C.Party → Parts C)) := do
  let revealed ← exchange (revealOut i own)
  idealReveal hash D priv i own committed revealed

/-- **The ideal seed generation** of operator `i` with the parts `own`. -/
def seedGenIdeal (i : C.Party) (own : Parts C) :
    PartyM hs C E G (Tsig.Keys C × (C.Party → Parts C)) := do
  let commitments ← localStep (idealCommitments hash D priv i own)
  let committed ← exchange (commitOut i commitments)
  idealCommit hash D priv i own committed

/-- **The ideal seed phase** with the parts `own` of the operators and the private values `priv`,
with the views as a ghost output. -/
def seedPhaseIdealWith (A : NetAdversary hs C E) (own : C.Party → Parts C) :
    OracleComp (unifSpec + hs) ((A.State × (C.Party → Option (Tsig.Keys C)) × Bool) ×
      (C.Party → Option (C.Party → Parts C))) := do
  let state ← A.start
  let (state, out) ← executePhase publicRoles D A setupRounds state fun i =>
    (seedGenIdeal hash D priv i (own i) : PartyM hs C E RealSpec _)
  let keys := fun i => (out i).map Prod.fst
  let (state, ok) ← voteRound publicRoles D A state fun i => (keys i).map fun k =>
    hash.voteSeed k.publicParam
  pure ((state, keys, ok), fun i => (out i).map Prod.snd)

end Programs

/-- **The public parts agree**. The parts of each honest operator agree on the parameter part,
on the part of each term that the coalition holds and on the pair part of each corrupt
operator. -/
def PublicAgree (D : Coalition C) (own own' : C.Party → Parts C) : Prop :=
  ∀ i, i ∉ D.1 → (own i).parameter = (own' i).parameter ∧
    (∀ T, KnownTo D.1 T → (own i).term T = (own' i).term T) ∧
    ∀ j, j ∈ D.1 → (own i).pair j = (own' i).pair j

private theorem revealTo_eq_of_publicAgree {D : Coalition C} {own own' : C.Party → Parts C}
    (h : PublicAgree D own own') {i j : C.Party} (hi : i ∉ D.1) (hj : j ∈ D.1) :
    revealTo .seedGen (own i) i j = revealTo .seedGen (own' i) i j := by
  obtain ⟨hp, ht, hpair⟩ := h i hi
  simp only [revealTo, ↓reduceIte, hp, hpair j hj, List.cons_append, List.nil_append,
    List.cons.injEq, List.append_cancel_right_eq, true_and]
  refine List.map_congr_left fun T hT => ht T ⟨j, hj, ?_⟩
  exact (List.mem_filter.1 hT).2 |> fun h => (of_decide_eq_true h).2

/-- The sender and receiver determine the reveal length independently of the parts. -/
theorem length_revealTo (c c' : Parts C) (i j : C.Party) :
    (revealTo .seedGen c i j).length = (revealTo .seedGen c' i j).length := by
  simp [revealTo]

private theorem idealCommitments_eq (hash : Hash C (OracleComp (unifSpec + hs))) {D : Coalition C}
    (priv : SeedPriv C) {own own' : C.Party → Parts C} (h : PublicAgree D own own') {i : C.Party}
    (hi : i ∉ D.1) :
    idealCommitments hash D priv i (own i) = idealCommitments hash D priv i (own' i) := by
  unfold idealCommitments
  congr 1
  funext j
  by_cases hj : j ∈ D.1
  · simp only [hj, not_true_eq_false, ↓reduceIte, revealTo_eq_of_publicAgree h hi hj]
  · simp only [hj, not_false_eq_true, ↓reduceIte]

/-- The parameter part that operator `i` reads from the reveal of operator `j`. -/
theorem readReveal_parameter (own : Parts C) (i j : C.Party) :
    (readReveal .seedGen (revealTo .seedGen own j i) i j).parameter = own.parameter := by
  simp [readReveal, revealTo]

/-- The part of a shared term that operator `i` reads from the reveal of operator `j`. -/
theorem readReveal_term (own : Parts C) (i j : C.Party) {T : C.Term} (hT : T ∈ sharedTerms j i) :
    (readReveal .seedGen (revealTo .seedGen own j i) i j).term T = own.term T := by
  simp only [readReveal, revealTo, ↓reduceIte, List.getD_eq_getElem?_getD, List.cons_append]
  rw [Nat.add_comm 1, List.getElem?_cons_succ,
    List.nil_append, List.getElem?_append_left (by simpa using List.idxOf_lt_length_of_mem hT),
    List.getElem?_map, List.getElem?_idxOf hT]
  rfl

/-- The canonical pair contains the two distinct operators in either order. -/
theorem pairOf_cases (i j : C.Party) (h : i ≠ j) :
    ((C.pairOf i j h).1.1 = i ∧ (C.pairOf i j h).1.2 = j) ∨
      ((C.pairOf i j h).1.1 = j ∧ (C.pairOf i j h).1.2 = i) := by
  unfold Committee.pairOf
  split_ifs <;> simp

/-- `deriveKeysIdeal` reads the parameter parts, the parts of the terms that the coalition holds,
and the pair parts with a corrupt operator. -/
private theorem deriveKeysIdeal_congr (hash : Hash C (OracleComp (unifSpec + hs))) (D : Coalition C)
    (priv : SeedPriv C) (i : C.Party) {view view' : C.Party → Parts C}
    (hp : ∀ j, (view j).parameter = (view' j).parameter)
    (ht : ∀ T j, i ∈ C.holders T → KnownTo D.1 T → j ∈ C.holders T → (view j).term T = (view' j).term T)
    (hpair : ∀ j, j ∈ D.1 → j ≠ i → (view i).pair j = (view' i).pair j ∧ (view j).pair i = (view' j).pair i) :
    deriveKeysIdeal hash D priv i view = deriveKeysIdeal hash D priv i view' := by
  unfold deriveKeysIdeal
  have e1 : (C.parties.map fun j => (view j).parameter) = C.parties.map fun j => (view' j).parameter :=
    List.map_congr_left fun j _ => hp j
  have e2 : (C.terms.mapM fun T => if i ∈ C.holders T then
      (if KnownTo D.1 T then hash.derive .seedGen .term
        ((C.parties.filter (· ∈ C.holders T)).map fun j => (view j).term T) else pure (priv.term T))
      else pure zeroSeed) = (C.terms.mapM fun T => if i ∈ C.holders T then
      (if KnownTo D.1 T then hash.derive .seedGen .term
        ((C.parties.filter (· ∈ C.holders T)).map fun j => (view' j).term T) else pure (priv.term T))
      else pure zeroSeed) := by
    congr 1
    funext T
    by_cases hi : i ∈ C.holders T
    · by_cases hk : KnownTo D.1 T
      · simp only [hi, hk, ↓reduceIte]
        congr 1
        refine List.map_congr_left fun j hj => ht T j hi hk ?_
        exact of_decide_eq_true (List.mem_filter.1 hj).2
      · simp only [hi, hk, ↓reduceIte]
    · simp only [hi, ↓reduceIte]
  have e3 : (C.parties.mapM fun j => if h : j = i then pure zeroSeed else
      (if j ∈ D.1 then hash.derive .seedGen .pair
        [(view (C.pairOf i j (Ne.symm h)).1.1).pair (C.pairOf i j (Ne.symm h)).1.2,
          (view (C.pairOf i j (Ne.symm h)).1.2).pair (C.pairOf i j (Ne.symm h)).1.1]
      else pure (priv.pair (C.pairOf i j (Ne.symm h))))) =
      (C.parties.mapM fun j => if h : j = i then pure zeroSeed else
      (if j ∈ D.1 then hash.derive .seedGen .pair
        [(view' (C.pairOf i j (Ne.symm h)).1.1).pair (C.pairOf i j (Ne.symm h)).1.2,
          (view' (C.pairOf i j (Ne.symm h)).1.2).pair (C.pairOf i j (Ne.symm h)).1.1]
      else pure (priv.pair (C.pairOf i j (Ne.symm h))))) := by
    congr 1
    funext j
    by_cases hji : j = i
    · simp only [hji, ↓reduceDIte]
    · simp only [hji, ↓reduceDIte]
      by_cases hj : j ∈ D.1
      · simp only [hj, ↓reduceIte]
        obtain ⟨a, b⟩ := hpair j hj hji
        rcases pairOf_cases i j (Ne.symm hji) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
        · rw [a, b]
        · rw [a, b]
      · simp only [hj, ↓reduceIte]
  rw [e1, e2, e3]

/-- The view after the reveal round reads the same public parts from the reveals of two families
of parts that agree on the public parts. -/
private theorem deriveKeysIdeal_viewOf (hash : Hash C (OracleComp (unifSpec + hs))) {D : Coalition C}
    (priv : SeedPriv C) {own own' : C.Party → Parts C} (h : PublicAgree D own own') {i : C.Party}
    (hi : i ∉ D.1) (rev rev' : Mail C E)
    (hrev : ∀ k, k ≠ i → (k ∈ D.1 ∧ rev k = rev' k) ∨ (k ∉ D.1 ∧
      Msg.hashesOf (rev k) = revealTo .seedGen (own k) k i ∧
      Msg.hashesOf (rev' k) = revealTo .seedGen (own' k) k i)) :
    deriveKeysIdeal hash D priv i (viewOf i (own i) rev) =
      deriveKeysIdeal hash D priv i (viewOf i (own' i) rev') := by
  refine deriveKeysIdeal_congr hash D priv i (fun j => ?_) (fun T j hiT hk hjT => ?_) (fun j hj hji => ?_)
  · by_cases hji : j = i
    · subst hji; simp only [viewOf, ↓reduceIte]; exact (h j hi).1
    · rcases hrev j hji with ⟨-, he⟩ | ⟨hjD, ha, hb⟩
      · simp only [viewOf, hji, ↓reduceIte, he]
      · simp only [viewOf, hji, ↓reduceIte, ha, hb, readReveal_parameter]
        exact (h j hjD).1
  · by_cases hji : j = i
    · subst hji; simp only [viewOf, ↓reduceIte]; exact (h j hi).2.1 T hk
    · have hT : T ∈ sharedTerms j i := List.mem_filter.2 ⟨ThresholdLeanXmss.Dkg.mem_terms T,
        decide_eq_true ⟨hjT, hiT⟩⟩
      rcases hrev j hji with ⟨-, he⟩ | ⟨hjD, ha, hb⟩
      · simp only [viewOf, hji, ↓reduceIte, he]
      · simp only [viewOf, hji, ↓reduceIte, ha, hb, readReveal_term _ _ _ hT]
        exact (h j hjD).2.1 T hk
  · refine ⟨?_, ?_⟩
    · simp only [viewOf, ↓reduceIte]; exact (h i hi).2.2 j hj
    · rcases hrev j hji with ⟨-, he⟩ | ⟨hjD, -, -⟩
      · simp only [viewOf, hji, ↓reduceIte, he]
      · exact absurd hj hjD

/-- The openings read only the reveals of the corrupt operators and of the operator itself. -/
private theorem idealOpens_congr (hash : Hash C (OracleComp (unifSpec + hs))) (D : Coalition C)
    (priv : SeedPriv C) (i : C.Party) {rev rev' : Mail C E}
    (hrev : ∀ k, (k ∈ D.1 ∨ k = i) → rev k = rev' k) :
    idealOpens hash D priv i rev = idealOpens hash D priv i rev' := by
  unfold idealOpens
  congr 1
  funext k
  split_ifs with hk
  · rfl
  · rw [hrev k (by tauto)]

section Advance

variable (hash : Hash C (OracleComp (unifSpec + hs))) (D : Coalition C) (priv : SeedPriv C)

/-- Whether the inbox contains an abort frame. -/
def Aborts (inbox : Mail C E) : Prop := (C.parties.any fun j => Msg.isAbort (inbox j)) = true

private theorem advance_seedGenIdeal (i : C.Party) (own : Parts C) :
    advance (seedGenIdeal hash D priv i own : PartyM hs C E RealSpec _).run =
      idealCommitments hash D priv i own >>= fun cs =>
        pure (.wait (commitOut i cs) (exchangeResume (idealCommit hash D priv i own))) := by
  unfold seedGenIdeal
  rw [advance_localStep_bind]
  refine bind_congr fun cs => ?_
  rw [advance_exchange_bind]

private theorem advance_idealCommit (i : C.Party) (own : Parts C) (inbox : Mail C E) :
    advance (exchangeResume (idealCommit hash D priv i own : Mail C E → PartyM hs C E RealSpec _) inbox) =
      if Aborts inbox then pure (.done none) else
        pure (.wait (revealOut i own) (exchangeResume (idealReveal hash D priv i own inbox))) := by
  unfold exchangeResume Aborts
  split_ifs with ha
  · rfl
  · unfold idealCommit
    rw [advance_exchange_bind]
    rfl

/-- The condition of the reveal round of operator `i`. -/
def RevealChecks (i : C.Party) (own : Parts C) (committed revealed : Mail C E) (opens : List Seed) :
    Prop :=
  ∀ j, j ≠ i → (Msg.hashesOf (revealed j)).length = (revealTo .seedGen own j i).length ∧
    [opens.getD j.val zeroSeed] = Msg.hashesOf (committed j)

private theorem advance_idealReveal (i : C.Party) (own : Parts C) (committed revealed : Mail C E) :
    advance (exchangeResume (idealReveal hash D priv i own committed : Mail C E → PartyM hs C E RealSpec _)
      revealed) =
      if Aborts revealed then pure (.done none) else
        idealOpens hash D priv i revealed >>= fun opens =>
          if RevealChecks i own committed revealed opens then
            deriveKeysIdeal hash D priv i (viewOf i own revealed) >>= fun keys =>
              (C.parties.mapM fun j => hash.sharedKeys .seedGen ((sharedTerms i j).map keys.2.1)) >>=
                fun shared => pure (.wait (echoOut i keys shared)
                  (exchangeResume (idealEcho i keys shared (viewOf i own revealed))))
          else pure (.done none) := by
  unfold exchangeResume Aborts
  split_ifs with ha
  · rfl
  · unfold idealReveal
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

private theorem advance_idealEcho (i : C.Party) (keys : Seed × (C.Term → Seed) × (C.Party → Seed))
    (shared : List Seed) (view : C.Party → Parts C) (received : Mail C E) :
    advance (exchangeResume (idealEcho i keys shared view : Mail C E → PartyM hs C E RealSpec _) received) =
      if Aborts received then pure (.done none) else
        if ∀ j, j ≠ i → Msg.hashesOf (received j) = echoOf .seedGen keys shared j then
          pure (.done (some (keysOf keys, view)))
        else pure (.done none) := by
  unfold exchangeResume Aborts
  split_ifs with ha hc
  · rfl
  · unfold idealEcho
    rw [advance_require_bind]
    split_ifs
    rfl
  · unfold idealEcho
    rw [advance_require_bind]
    split_ifs
    rfl

end Advance

section Stages

variable (hash : Hash C (OracleComp (unifSpec + hs))) (D : Coalition C) (priv : SeedPriv C)

/-- The keys of a result of the executor, without the ghost views. -/
def projOut {σ : Type} (r : σ × (C.Party → Option (Tsig.Keys C × (C.Party → Parts C)))) :
    σ × (C.Party → Option (Tsig.Keys C)) :=
  (r.1, fun i => (r.2 i).map Prod.fst)

/-- The step of ideal operator `i` before the echo round, with its keys and shared keys `y`. -/
def echoStep (view : C.Party → Parts C)
    (y : Option ((Seed × (C.Term → Seed) × (C.Party → Seed)) × List Seed)) (i : C.Party) :
    Step hs C E RealSpec (Tsig.Keys C × (C.Party → Parts C)) :=
  match y with
  | none => .done none
  | some y => .wait (echoOut i y.1 y.2) (exchangeResume (idealEcho i y.1 y.2 view))

/-- The steps of the ideal operators before the echo round, with the views `views`. -/
def echoSteps (views : C.Party → C.Party → Parts C)
    (ys : C.Party → Option ((Seed × (C.Term → Seed) × (C.Party → Seed)) × List Seed)) (i : C.Party) :
    Step hs C E RealSpec (Tsig.Keys C × (C.Party → Parts C)) :=
  echoStep (views i) (ys i) i

/-- An operator has already stopped before the echo round exactly when it has no reveal result. -/
theorem echoSteps_isDone (views : C.Party → C.Party → Parts C)
    (ys : C.Party → Option ((Seed × (C.Term → Seed) × (C.Party → Seed)) × List Seed)) (i : C.Party) :
    (echoSteps (hs := hs) (E := E) views ys i).isDone ↔ ys i = none := by
  unfold echoSteps echoStep
  cases ys i <;> simp [Step.isDone]

/-- The step before the echo round has no output. -/
theorem echoSteps_output (views : C.Party → C.Party → Parts C)
    (ys : C.Party → Option ((Seed × (C.Term → Seed) × (C.Party → Seed)) × List Seed)) (i : C.Party) :
    (echoSteps (hs := hs) (E := E) views ys i).output = none := by
  unfold echoSteps echoStep
  cases ys i <;> rfl

private theorem echoSteps_outbox (views views' : C.Party → C.Party → Parts C)
    (ys : C.Party → Option ((Seed × (C.Term → Seed) × (C.Party → Seed)) × List Seed)) (i : C.Party) :
    (echoSteps (hs := hs) (E := E) views ys i).outbox = (echoSteps (hs := hs) (E := E) views' ys i).outbox := by
  unfold echoSteps echoStep
  cases ys i <;> rfl

private theorem echoSteps_delivered (views views' : C.Party → C.Party → Parts C)
    (ys : C.Party → Option ((Seed × (C.Term → Seed) × (C.Party → Seed)) × List Seed)) (i : C.Party) :
    (echoSteps (hs := hs) (E := E) views ys i).delivered =
      (echoSteps (hs := hs) (E := E) views' ys i).delivered := by
  unfold echoSteps echoStep
  cases ys i <;> rfl

/-- The keys after the echo round. -/
def echoResult (ys : C.Party → Option ((Seed × (C.Term → Seed) × (C.Party → Seed)) × List Seed))
    (j : C.Party) (inbox : Mail C E) : Option (Tsig.Keys C) :=
  match ys j with
  | none => none
  | some y => if j ∈ D.1 then none else if Aborts inbox then none else
      if ∀ k, k ≠ j → Msg.hashesOf (inbox k) = echoOf .seedGen y.1 y.2 k then some (keysOf y.1) else none

private theorem resumeStep_echoSteps (views : C.Party → C.Party → Parts C)
    (ys : C.Party → Option ((Seed × (C.Term → Seed) × (C.Party → Seed)) × List Seed)) (j : C.Party)
    (inbox : Mail C E) :
    (fun s => s.output.map Prod.fst) <$>
      resumeStep (publicRoles (hs := hs)) D j inbox (echoSteps (hs := hs) (E := E) views ys j) =
      pure (echoResult D ys j inbox) := by
  unfold echoSteps echoStep echoResult
  cases ys j with
  | none => rfl
  | some y =>
    simp only [resumeStep]
    by_cases hj : j ∈ D.1
    · simp [hj, Step.output]
    · simp only [hj, ↓reduceIte, publicRoles, advance_idealEcho]
      split_ifs <;> simp [Step.output]

/-- Applying a function at each index commutes with sequencing the computations. -/
theorem sequenceFin_map_pi {m : Type → Type} [Monad m] [LawfulMonad m] {β γ : Type} :
    ∀ {k : ℕ} (f : Fin k → β → γ) (c : Fin k → m β),
      (fun v j => f j (v j)) <$> OverPermutation.sequenceFin c =
        OverPermutation.sequenceFin (fun j => f j <$> c j)
  | 0, f, c => by
    simp only [OverPermutation.sequenceFin, map_pure]
    congr 1
    funext j
    exact j.elim0
  | k + 1, f, c => by
    simp only [OverPermutation.sequenceFin, map_bind, bind_map_left, map_pure]
    refine bind_congr fun a => ?_
    rw [← sequenceFin_map_pi (fun i : Fin k => f i.succ) (fun i : Fin k => c i.succ), bind_map_left]
    refine bind_congr fun v => ?_
    congr 1
    funext j
    cases j using Fin.cases <;> rfl

/-- A common function on the outputs commutes with sequencing the computations. -/
theorem sequenceFin_map_comp {m : Type → Type} [Monad m] [LawfulMonad m] {β γ : Type} (f : β → γ)
    {k : ℕ} (c : Fin k → m β) :
    (fun v => f ∘ v) <$> OverPermutation.sequenceFin c =
      OverPermutation.sequenceFin (fun j => f <$> c j) :=
  sequenceFin_map_pi (fun _ => f) c

/-- Resuming all echo steps gives the projected keys of the echo round. -/
theorem sequenceFin_echoSteps {σ : Type} (w : C.Party → C.Party → Parts C)
    (ys : C.Party → Option ((Seed × (C.Term → Seed) × (C.Party → Seed)) × List Seed))
    (inboxes : C.Party → Mail C E) (st : σ) :
    (OverPermutation.sequenceFin (fun j => resumeStep (publicRoles (hs := hs)) D j (inboxes j)
        (echoSteps (hs := hs) (E := E) w ys j)) >>= fun a =>
      (pure (projOut (st, fun i => (a i).output)) : OracleComp (unifSpec + hs) _)) =
      pure (st, fun j => echoResult D ys j (inboxes j)) := by
  have hg : ∀ a : C.Party → Step hs C E RealSpec (Tsig.Keys C × (C.Party → Parts C)),
      projOut (st, fun i => (a i).output) =
        (fun v => (st, v)) ((fun t => t.output.map Prod.fst) ∘ a) := fun _ => rfl
  simp only [hg]
  rw [bind_pure_comp, ← Functor.map_map, sequenceFin_map_comp]
  simp only [resumeStep_echoSteps, sequenceFin_pure, map_pure]

/-- The keys after the echo round do not depend on the views. -/
private theorem executeRounds_echoSteps (A : NetAdversary hs C E) (state : A.State)
    (views views' : C.Party → C.Party → Parts C)
    (ys : C.Party → Option ((Seed × (C.Term → Seed) × (C.Party → Seed)) × List Seed)) :
    projOut <$> executeRounds publicRoles D A 1 state (echoSteps (hs := hs) views ys) =
      projOut <$> executeRounds publicRoles D A 1 state (echoSteps (hs := hs) views' ys) := by
  simp only [executeRounds, echoSteps_isDone]
  split_ifs with hc
  · simp only [map_pure, projOut, echoSteps_output]
  · rw [stepRound_eq, stepRound_eq]
    have hadv : (fun c i => if c ∈ D.1 ∧ i ∉ D.1 then
        (echoSteps (hs := hs) (E := E) views ys i).outbox c else none) =
        fun c i => if c ∈ D.1 ∧ i ∉ D.1 then
          (echoSteps (hs := hs) (E := E) views' ys i).outbox c else none := by
      funext c i
      rw [echoSteps_outbox views views']
    rw [hadv]
    simp only [bind_assoc, pure_bind, map_bind]
    refine bind_congr fun x => ?_
    have hin : ∀ j, roundInbox D x.2 (echoSteps (hs := hs) (E := E) views ys) j =
        roundInbox D x.2 (echoSteps (hs := hs) (E := E) views' ys) j := fun j => by
      funext k
      simp only [roundInbox, echoSteps_delivered views views']
    simp only [hin, map_pure]
    rw [sequenceFin_echoSteps, sequenceFin_echoSteps]

/-- The steps of the ideal operators before the reveal round, after the commit inboxes `ib`. -/
def revealSteps (own : C.Party → Parts C) (ib : C.Party → Mail C E) (i : C.Party) :
    Step hs C E RealSpec (Tsig.Keys C × (C.Party → Parts C)) :=
  if i ∈ D.1 ∨ Aborts (ib i) then .done none else
    .wait (revealOut i (own i)) (exchangeResume (idealReveal hash D priv i (own i) (ib i)))

/-- Before the reveal round, an operator has stopped if and only if it belongs to the coalition
or its commit inbox contains an abort. -/
theorem revealSteps_isDone (own : C.Party → Parts C) (ib : C.Party → Mail C E) (i : C.Party) :
    (revealSteps hash D priv own ib i).isDone ↔ i ∈ D.1 ∨ Aborts (ib i) := by
  unfold revealSteps
  split_ifs with h <;> simp [Step.isDone, h]

/-- The step before the reveal round has no output. -/
theorem revealSteps_output (own : C.Party → Parts C) (ib : C.Party → Mail C E) (i : C.Party) :
    (revealSteps hash D priv own ib i).output = none := by
  unfold revealSteps
  split_ifs <;> rfl

private theorem revealSteps_outbox {own own' : C.Party → Parts C} (h : PublicAgree D own own')
    (ib : C.Party → Mail C E) {c i : C.Party} (hc : c ∈ D.1) (hi : i ∉ D.1) :
    (revealSteps hash D priv own ib i).outbox c = (revealSteps hash D priv own' ib i).outbox c := by
  unfold revealSteps
  split_ifs
  · rfl
  · have hci : c ≠ i := fun e => hi (e ▸ hc)
    simp only [Step.outbox, revealOut, hci, ↓reduceIte, revealTo_eq_of_publicAgree h hi hc]

private theorem revealInbox_honest (own : C.Party → Parts C) (ib : C.Party → Mail C E)
    (sent : C.Party → C.Party → Option (Msg E)) (j k : C.Party) (hk : k ∉ D.1) :
    roundInbox D sent (revealSteps hash D priv own ib) j k =
      if Aborts (ib k) then some .abort else revealOut k (own k) j := by
  simp only [roundInbox, hk, ↓reduceIte, revealSteps, false_or]
  split_ifs <;> rfl

private theorem isAbort_revealOut (k : C.Party) (c : Parts C) (j : C.Party) :
    Msg.isAbort (revealOut (E := E) k c j) = false := by
  unfold revealOut
  split_ifs <;> rfl

/-- The keys and the shared keys of operator `j` after the reveal round, or `none`. -/
def revealResult (own : C.Party → Parts C) (ib rev : C.Party → Mail C E) (j : C.Party) :
    OracleComp (unifSpec + hs) (Option ((Seed × (C.Term → Seed) × (C.Party → Seed)) × List Seed)) :=
  if j ∈ D.1 ∨ Aborts (ib j) then pure none else if Aborts (rev j) then pure none else
    idealOpens hash D priv j (rev j) >>= fun opens =>
      if RevealChecks j (own j) (ib j) (rev j) opens then
        deriveKeysIdeal hash D priv j (viewOf j (own j) (rev j)) >>= fun keys =>
          (C.parties.mapM fun k => hash.sharedKeys .seedGen ((sharedTerms j k).map keys.2.1)) >>=
            fun shared => pure (some (keys, shared))
      else pure none

/-- The reveal result and the operator's view determine its next echo step. -/
theorem resumeStep_revealSteps (own : C.Party → Parts C) (ib : C.Party → Mail C E)
    (sent : C.Party → C.Party → Option (Msg E)) (j : C.Party) :
    resumeStep (publicRoles (hs := hs)) D j (roundInbox D sent (revealSteps hash D priv own ib) j)
        (revealSteps hash D priv own ib j) =
      (fun y => echoStep (viewOf j (own j) (roundInbox D sent (revealSteps hash D priv own ib) j)) y j) <$>
        revealResult hash D priv own ib (roundInbox D sent (revealSteps hash D priv own ib)) j := by
  unfold revealResult
  by_cases hd : j ∈ D.1 ∨ Aborts (ib j)
  · simp only [revealSteps, hd, ↓reduceIte, resumeStep, map_pure]
    rfl
  · have hj : j ∉ D.1 := fun h => hd (Or.inl h)
    have hs : revealSteps hash D priv own ib j =
        .wait (revealOut j (own j)) (exchangeResume (idealReveal hash D priv j (own j) (ib j))) := by
      simp only [revealSteps, hd, ↓reduceIte]
    have hib : ¬ Aborts (ib j) := fun h => hd (Or.inr h)
    rw [hs]
    simp only [resumeStep, hj, hib, or_self, ↓reduceIte, publicRoles]
    rw [advance_idealReveal]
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

/-- The reveal results of two families of parts that agree on the public parts are equal. -/
private theorem revealResult_eq {own own' : C.Party → Parts C} (h : PublicAgree D own own')
    (ib : C.Party → Mail C E) (sent : C.Party → C.Party → Option (Msg E)) (j : C.Party) :
    revealResult hash D priv own ib (roundInbox D sent (revealSteps hash D priv own ib)) j =
      revealResult hash D priv own' ib (roundInbox D sent (revealSteps hash D priv own' ib)) j := by
  set R := roundInbox D sent (revealSteps hash D priv own ib)
  set R' := roundInbox D sent (revealSteps hash D priv own' ib)
  unfold revealResult
  by_cases hd : j ∈ D.1 ∨ Aborts (ib j)
  · simp only [hd, ↓reduceIte]
  have hj : j ∉ D.1 := fun h => hd (Or.inl h)
  simp only [hd, ↓reduceIte]
  have hcorrupt : ∀ k, k ∈ D.1 → R j k = R' j k := fun k hk => by
    simp only [R, R', roundInbox, hk, ↓reduceIte]
  have hab : (C.parties.any fun k => Msg.isAbort (R j k)) =
      C.parties.any fun k => Msg.isAbort (R' j k) := by
    congr 1
    funext k
    by_cases hk : k ∈ D.1
    · rw [hcorrupt k hk]
    · simp only [R, R', revealInbox_honest hash D priv _ ib sent j k hk]
      split_ifs <;> simp only [isAbort_revealOut]
  have habI : Aborts (R j) ↔ Aborts (R' j) := by unfold Aborts; rw [hab]
  simp only [habI]
  split_ifs with ha
  · rfl
  -- No honest operator aborted, so each honest operator sent its reveal.
  have hlive : ∀ k, k ∉ D.1 → ¬ Aborts (ib k) := fun k hk hk' => ha (by
    unfold Aborts
    refine List.any_eq_true.2 ⟨k, List.mem_finRange k, ?_⟩
    simp only [R', revealInbox_honest hash D priv _ ib sent j k hk, hk', ↓reduceIte]
    rfl)
  have hhon : ∀ k, k ∉ D.1 → R j k = revealOut k (own k) j ∧ R' j k = revealOut k (own' k) j :=
    fun k hk => by
      simp only [R, R', revealInbox_honest hash D priv _ ib sent j k hk, hlive k hk, ↓reduceIte,
        and_self]
  have hopen : idealOpens hash D priv j (R j) = idealOpens hash D priv j (R' j) :=
    idealOpens_congr hash D priv j fun k hk => by
      rcases hk with hk | rfl
      · exact hcorrupt k hk
      · rw [(hhon k hj).1, (hhon k hj).2]
        simp only [revealOut, ↓reduceIte]
  rw [hopen]
  refine bind_congr fun opens => ?_
  have hlen : ∀ k, k ≠ j → (Msg.hashesOf (R j k)).length = (Msg.hashesOf (R' j k)).length := by
    intro k hkj
    by_cases hk : k ∈ D.1
    · rw [hcorrupt k hk]
    · rw [(hhon k hk).1, (hhon k hk).2]
      simp only [revealOut, Ne.symm hkj, ↓reduceIte, Msg.hashesOf]
      exact length_revealTo _ _ _ _
  have hcheck : RevealChecks j (own j) (ib j) (R j) opens ↔
      RevealChecks j (own' j) (ib j) (R' j) opens := by
    unfold RevealChecks
    refine forall_congr' fun k => imp_congr_right fun hkj => ?_
    rw [hlen k hkj, length_revealTo (own j) (own' j)]
  simp only [hcheck]
  split_ifs
  · rw [deriveKeysIdeal_viewOf hash priv h hj (R j) (R' j) fun k hkj => by
      by_cases hk : k ∈ D.1
      · exact Or.inl ⟨hk, hcorrupt k hk⟩
      · refine Or.inr ⟨hk, ?_, ?_⟩
        · rw [(hhon k hk).1]
          simp only [revealOut, Ne.symm hkj, ↓reduceIte, Msg.hashesOf]
        · rw [(hhon k hk).2]
          simp only [revealOut, Ne.symm hkj, ↓reduceIte, Msg.hashesOf]]
  · rfl

/-- The keys after the reveal and the echo rounds are the same for two families of parts that
agree on the public parts. -/
private theorem executeRounds_revealSteps (A : NetAdversary hs C E) (state : A.State)
    {own own' : C.Party → Parts C} (h : PublicAgree D own own') (ib : C.Party → Mail C E) :
    projOut <$> executeRounds publicRoles D A 2 state (revealSteps hash D priv own ib) =
      projOut <$> executeRounds publicRoles D A 2 state (revealSteps hash D priv own' ib) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, executeRounds.eq_2, executeRounds.eq_2]
  simp only [revealSteps_isDone]
  split_ifs with hc
  · simp only [map_pure, projOut, revealSteps_output]
  · rw [stepRound_eq, stepRound_eq]
    have hadv : (fun c i => if c ∈ D.1 ∧ i ∉ D.1 then
        (revealSteps hash D priv own ib i).outbox c else none) =
        fun c i => if c ∈ D.1 ∧ i ∉ D.1 then
          (revealSteps hash D priv own' ib i).outbox c else none := by
      funext c i
      split_ifs with hci
      · exact revealSteps_outbox hash D priv h ib hci.1 hci.2
      · rfl
    rw [hadv]
    simp only [bind_assoc, pure_bind, map_bind]
    refine bind_congr fun x => ?_
    simp only [resumeStep_revealSteps]
    rw [← sequenceFin_map_pi, ← sequenceFin_map_pi, bind_map_left, bind_map_left]
    have hY : revealResult hash D priv own ib (roundInbox D x.2 (revealSteps hash D priv own ib)) =
        revealResult hash D priv own' ib (roundInbox D x.2 (revealSteps hash D priv own' ib)) :=
      funext fun j => revealResult_eq hash D priv h ib x.2 j
    rw [hY]
    refine bind_congr fun ys => ?_
    exact executeRounds_echoSteps D A x.1
      (fun j => viewOf j (own j) (roundInbox D x.2 (revealSteps hash D priv own ib) j))
      (fun j => viewOf j (own' j) (roundInbox D x.2 (revealSteps hash D priv own' ib) j)) ys

/-- The steps of the ideal operators before the commit round, with the commitments `cs`. -/
def commitSteps (own : C.Party → Parts C) (cs : C.Party → List Seed) (i : C.Party) :
    Step hs C E RealSpec (Tsig.Keys C × (C.Party → Parts C)) :=
  if i ∈ D.1 then .done none else
    .wait (commitOut i (cs i)) (exchangeResume (idealCommit hash D priv i (own i)))

/-- Before the commit round, exactly the operators in the coalition have stopped. -/
theorem commitSteps_isDone (own : C.Party → Parts C) (cs : C.Party → List Seed) (i : C.Party) :
    (commitSteps (E := E) hash D priv own cs i).isDone ↔ i ∈ D.1 := by
  unfold commitSteps
  split_ifs with h <;> simp [Step.isDone, h]

/-- The step before the commit round has no output. -/
theorem commitSteps_output (own : C.Party → Parts C) (cs : C.Party → List Seed) (i : C.Party) :
    (commitSteps (E := E) hash D priv own cs i).output = none := by
  unfold commitSteps
  split_ifs <;> rfl

private theorem commitSteps_outbox (own own' : C.Party → Parts C) (cs : C.Party → List Seed) (i : C.Party) :
    (commitSteps (E := E) hash D priv own cs i).outbox = (commitSteps (E := E) hash D priv own' cs i).outbox := by
  unfold commitSteps
  split_ifs <;> rfl

private theorem commitSteps_delivered (own own' : C.Party → Parts C) (cs : C.Party → List Seed)
    (i : C.Party) :
    (commitSteps (E := E) hash D priv own cs i).delivered = (commitSteps (E := E) hash D priv own' cs i).delivered := by
  unfold commitSteps
  split_ifs <;> rfl

/-- The commit inbox determines the next reveal step. -/
theorem resumeStep_commitSteps (own : C.Party → Parts C) (cs : C.Party → List Seed)
    (ib : C.Party → Mail C E) (j : C.Party) :
    resumeStep (publicRoles (hs := hs)) D j (ib j) (commitSteps hash D priv own cs j) =
      pure (revealSteps hash D priv own ib j) := by
  unfold commitSteps revealSteps
  by_cases hj : j ∈ D.1
  · simp only [hj, ↓reduceIte, true_or, resumeStep]
  · simp only [hj, ↓reduceIte, false_or, resumeStep, publicRoles, advance_idealCommit]
    split_ifs <;> rfl

/-- The keys after the three rounds are the same for two families of parts that agree on the
public parts, with the same commitments. -/
private theorem executeRounds_commitSteps (A : NetAdversary hs C E) (state : A.State)
    {own own' : C.Party → Parts C} (h : PublicAgree D own own') (cs : C.Party → List Seed) :
    projOut <$> executeRounds publicRoles D A 3 state (commitSteps hash D priv own cs) =
      projOut <$> executeRounds publicRoles D A 3 state (commitSteps hash D priv own' cs) := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, executeRounds.eq_2, executeRounds.eq_2]
  simp only [commitSteps_isDone]
  split_ifs with hc
  · simp only [map_pure, projOut, commitSteps_output]
  · rw [stepRound_eq, stepRound_eq]
    simp only [commitSteps_outbox hash D priv own own' cs]
    simp only [bind_assoc, pure_bind, map_bind]
    refine bind_congr fun x => ?_
    have hin : roundInbox D x.2 (commitSteps hash D priv own cs) =
        roundInbox D x.2 (commitSteps hash D priv own' cs) := by
      funext j k
      simp only [roundInbox, commitSteps_delivered hash D priv own own' cs]
    rw [hin]
    simp only [resumeStep_commitSteps, sequenceFin_pure, pure_bind]
    exact executeRounds_revealSteps hash D priv A x.1 h _

/-- The first steps of the ideal operators are the steps before the commit round. -/
theorem startSteps_seedGenIdeal (own : C.Party → Parts C) :
    startSteps publicRoles D (fun i => (seedGenIdeal hash D priv i (own i) : PartyM hs C E RealSpec _)) =
      (fun cs => commitSteps hash D priv own cs) <$> OverPermutation.sequenceFin
        (fun i => if i ∈ D.1 then pure [] else idealCommitments hash D priv i (own i)) := by
  unfold startSteps
  refine Eq.trans ?_ (sequenceFin_map_pi (fun j c => if j ∈ D.1 then Step.done none else
    Step.wait (commitOut j c) (exchangeResume (idealCommit hash D priv j (own j)))) _).symm
  congr 1
  funext i
  by_cases hi : i ∈ D.1
  · simp only [hi, ↓reduceIte, map_pure]
  · simp only [hi, ↓reduceIte, publicRoles, advance_seedGenIdeal, map_eq_bind_pure_comp]
    rfl

private theorem bind_eq_map_bind_of {m : Type → Type} [Monad m] [LawfulMonad m] {α β γ : Type} (x : m α)
    (f : α → β) (g : β → m γ) (k : α → m γ) (hk : ∀ a, k a = g (f a)) :
    x >>= k = (f <$> x) >>= g := by
  rw [bind_map_left]
  exact bind_congr hk

/-- In the ideal seed phase, the run on two families of parts that agree on the public parts
gives the same law of the result without the ghost views. -/
theorem seedPhaseIdealWith_fst_eq (A : NetAdversary hs C E) {own own' : C.Party → Parts C}
    (h : PublicAgree D own own') :
    Prod.fst <$> seedPhaseIdealWith hash D priv A own =
      Prod.fst <$> seedPhaseIdealWith hash D priv A own' := by
  let G : A.State × (C.Party → Option (Tsig.Keys C)) →
      OracleComp (unifSpec + hs) (A.State × (C.Party → Option (Tsig.Keys C)) × Bool) := fun p =>
    voteRound publicRoles D A p.1 (fun i => (p.2 i).map fun k => hash.voteSeed k.publicParam) >>=
      fun q => pure (q.1, p.2, q.2)
  have hX : OverPermutation.sequenceFin
      (fun i => if i ∈ D.1 then pure [] else idealCommitments hash D priv i (own i)) =
      OverPermutation.sequenceFin
        (fun i => if i ∈ D.1 then pure [] else idealCommitments hash D priv i (own' i)) := by
    congr 1
    funext i
    split_ifs with hi
    · rfl
    · exact idealCommitments_eq hash priv h hi
  unfold seedPhaseIdealWith executePhase
  simp only [map_bind, startSteps_seedGenIdeal, bind_map_left, bind_assoc]
  refine bind_congr fun s => ?_
  rw [hX]
  refine bind_congr fun cs => ?_
  refine (bind_eq_map_bind_of _ projOut G _ fun r => ?_).trans
    ((congrArg (· >>= G) (executeRounds_commitSteps hash D priv A s h cs)).trans
      (bind_eq_map_bind_of _ projOut G _ fun r => ?_).symm)
  · obtain ⟨st, out⟩ := r
    simp only [G, projOut, map_pure]
  · obtain ⟨st, out⟩ := r
    simp only [G, projOut, map_pure]

end Stages

end ThresholdLeanXmss.Dkg.SeedGeneration
