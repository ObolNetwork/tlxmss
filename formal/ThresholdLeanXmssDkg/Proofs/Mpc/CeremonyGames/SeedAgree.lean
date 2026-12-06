module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.CommitRevealEcho
public import ThresholdLeanXmssDkg.Proofs.Vote
public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.SeedCollision

/-!
# Agreement after seed generation

Cache answers recover the reveals and echoes of honest operators that keep keys. A disagreement
between those keys implies a collision in the relevant hash answers.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open EthLib.Cryptography.Hash.Keccak (digestEquiv Lanes4)
open EthLib.Base (listEquivByteArray)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable Set.monad

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
  {C : Committee} {E : Type}

/-! ## The answers of the last cache -/

/-- **Cache answers.** Hash queries take their answers from the cache. Other queries can return
any answer. -/
def cacheAnswer (c : hs.QueryCache) : QueryImpl (unifSpec + StreamWorld hs C) Set := fun t =>
  match t with
  | .inr (.inl x) => {u | c x = some u}
  | _ => Set.univ

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
private theorem cacheAnswer_mono {c c' : hs.QueryCache} (hle : c ≤ c')
    (t : (unifSpec + StreamWorld hs C).Domain) :
    cacheAnswer (C := C) c t ⊆ cacheAnswer c' t := by
  rcases t with n | x | x
  · exact fun _ h => h
  · exact fun u hu => hle hu
  · exact fun _ h => h

/-- One call of the world has an answer of the cache after it. -/
private theorem worldImpl_cacheAnswer {t : (unifSpec + StreamWorld hs C).Domain} {w : World hs C}
    {p : (unifSpec + StreamWorld hs C).Range t × World hs C}
    (h : p ∈ support ((worldImpl t).run w)) : p.1 ∈ cacheAnswer p.2.1 t := by
  rcases t with n | x | x
  · trivial
  · have e : (worldImpl (C := C) (.inr (.inl x))).run w =
        (fun r => (r.1, (r.2, w.2))) <$> (hs.randomOracle x).run w.1 := rfl
    rw [e] at h
    change p.2.1 x = some p.1
    cases hc : w.1 x with
    | none =>
      rw [QueryImpl.withCaching_run_none _ hc] at h
      simp only [support_map, Set.mem_image] at h
      obtain ⟨r, ⟨u, _, rfl⟩, rfl⟩ := h
      exact QueryCache.cacheQuery_self _ _ _
    | some v =>
      rw [QueryImpl.withCaching_run_some _ hc] at h
      simp only [map_pure, support_pure, Set.mem_singleton_iff] at h
      subst h
      exact hc
  · trivial

/-- Each result of a run remains possible with the answers from any cache that extends the final
hash cache. -/
theorem run_cacheAnswer {α : Type} (oa : OracleComp (unifSpec + StreamWorld hs C) α) :
    ∀ (w : World hs C) (z : α × World hs C), z ∈ support ((simulateQ worldImpl oa).run w) →
      ∀ c, z.2.1 ≤ c → z.1 ∈ simulateQ (cacheAnswer c) oa := by
  induction oa using OracleComp.inductionOn with
  | pure b =>
    intro w z h c _
    rw [simulateQ_pure, StateT.run_pure] at h
    simp only [support_pure, Set.mem_singleton_iff] at h
    subst h
    rfl
  | query_bind t k ih =>
    intro w z h c hc
    have split : (simulateQ worldImpl (liftM (OracleSpec.query t) >>= k)).run w =
        (worldImpl t).run w >>= fun p => (simulateQ worldImpl (k p.1)).run p.2 := by
      simp
    rw [split] at h
    simp only [support_bind, Set.mem_iUnion] at h
    obtain ⟨p, hp, hz⟩ := h
    have hle : p.2.1 ≤ c := (run_support_le _ p.2 z hz).1.trans hc
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map]
    exact Set.mem_iUnion₂.2 ⟨p.1, cacheAnswer_mono hle t (worldImpl_cacheAnswer hp),
      ih p.1 p.2 z hz c hc⟩

/-- An output of a sequence of set computations comes from a possible intermediate result. -/
theorem mem_setBind {β γ : Type} {s : Set β} {f : β → Set γ} {c : γ} :
    c ∈ (s >>= f) ↔ ∃ b ∈ s, c ∈ f b := by
  simp only [Set.bind_def, Set.mem_iUnion₂, exists_prop]

/-- A pure set computation returns only its input. -/
theorem mem_setPure {β : Type} {a b : β} : a ∈ (pure b : Set β) ↔ a = b := Iff.rfl

/-! ## The steps of the seed generation with the answers of a cache -/

section Steps

open ThresholdLeanXmss.Dkg

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]

variable (hash : Hash C (OracleComp (unifSpec + StreamWorld hs C))) (c : hs.QueryCache)

/-- The keys of the seed generation from the result of `commitRevealEcho`. -/
def keysOf (k : Seed × (C.Term → Seed) × (C.Party → Seed)) : Tsig.Keys C :=
  ⟨halfOf 0 k.1, k.2.1, k.2.2⟩

/-- The view of operator `i` after the reveal round with the inbox `inbox`. -/
def viewOf (i : C.Party) (own : Parts C) (inbox : Mail C E) (j : C.Party) : Parts C :=
  if j = i then own else readReveal .seedGen (Msg.hashesOf (inbox j)) i j

/-- Before the echo round, an operator sends its echo and keeps keys only if every echo matches.
-/
private def EchoStage (i : C.Party) (k : Seed × (C.Term → Seed) × (C.Party → Seed)) (shared : List Seed)
    (step : Step (StreamWorld hs C) C E RealSpec (Tsig.Keys C)) : Prop :=
  ∃ resume, step = .wait (fun j => if j = i then none else some (.hashes (echoOf .seedGen k shared j))) resume ∧
    ∀ inbox next K, next ∈ simulateQ (cacheAnswer c) (advance (resume inbox)) →
      next.output = some K → K = keysOf k ∧ ∀ j, j ≠ i → Msg.hashesOf (inbox j) = echoOf .seedGen k shared j

/-- Before the reveal round, an operator sends its reveals. It then derives keys from its view and
hashes its shared seeds. -/
private def RevealStage (i : C.Party) (own : Parts C) (step : Step (StreamWorld hs C) C E RealSpec (Tsig.Keys C)) :
    Prop :=
  ∃ resume, step = .wait (fun j => if j = i then none else some (.hashes (revealTo .seedGen own i j)))
      resume ∧
    ∀ inbox next, next ∈ simulateQ (cacheAnswer c) (advance (resume inbox)) →
      next = .done none ∨ ∃ k shared,
        k ∈ simulateQ (cacheAnswer c) (deriveKeys hash .seedGen i (viewOf i own inbox)) ∧
        shared ∈ simulateQ (cacheAnswer c) (C.parties.mapM fun j =>
          hash.sharedKeys .seedGen ((sharedTerms i j).map k.2.1)) ∧
        EchoStage c i k shared next

/-- The step of operator `i` before the commit round. -/
private def CommitStage (i : C.Party) (own : Parts C) (step : Step (StreamWorld hs C) C E RealSpec (Tsig.Keys C)) :
    Prop :=
  ∃ outbox resume, step = .wait outbox resume ∧
    ∀ inbox next, next ∈ simulateQ (cacheAnswer c) (advance (resume inbox)) →
      next = .done none ∨ RevealStage hash c i own next

/-- An abort frame ends the exchange without an output. -/
theorem advance_exchangeResume_abort {α : Type}
    (f : Mail C E → PartyM (StreamWorld hs C) C E RealSpec α) (inbox : Mail C E)
    (h : (C.parties.any fun j => Msg.isAbort (inbox j)) = true) :
    advance (exchangeResume f inbox) = pure (.done none) := by
  simp only [exchangeResume, h, ↓reduceIte]
  rfl

/-- An operator continues with its inbox when no sender aborts. -/
theorem exchangeResume_of_not_abort {α : Type}
    (f : Mail C E → PartyM (StreamWorld hs C) C E RealSpec α) (inbox : Mail C E)
    (h : ¬ (C.parties.any fun j => Msg.isAbort (inbox j)) = true) :
    exchangeResume f inbox = (f inbox).run := by
  simp only [exchangeResume, h, Bool.false_eq_true, ↓reduceIte]

/-- The first step of the seed generation of an honest operator. -/
private theorem seedGen_commitStage (i : C.Party)
    (step : Step (StreamWorld hs C) C E RealSpec (Tsig.Keys C))
    (h : step ∈ simulateQ (cacheAnswer c) (advance (seedGen hash i).run)) :
    ∃ own, CommitStage hash c i own step := by
  unfold seedGen seedGenWith commitRevealEcho at h
  simp only [bind_assoc] at h
  rw [advance_localStep_bind, simulateQ_bind] at h
  obtain ⟨own, -, h⟩ := mem_setBind.1 h
  rw [advance_localStep_bind, simulateQ_bind] at h
  obtain ⟨commitments, -, h⟩ := mem_setBind.1 h
  rw [advance_exchange_bind, simulateQ_pure, mem_setPure] at h
  subst h
  refine ⟨own, _, _, rfl, fun inbox next hn => ?_⟩
  by_cases ha : (C.parties.any fun j => Msg.isAbort (inbox j)) = true
  · rw [advance_exchangeResume_abort _ _ ha, simulateQ_pure, mem_setPure] at hn
    exact Or.inl hn
  right
  rw [exchangeResume_of_not_abort _ _ ha, advance_exchange_bind, simulateQ_pure, mem_setPure] at hn
  subst hn
  refine ⟨_, rfl, fun inbox2 next hn => ?_⟩
  by_cases ha2 : (C.parties.any fun j => Msg.isAbort (inbox2 j)) = true
  · rw [advance_exchangeResume_abort _ _ ha2, simulateQ_pure, mem_setPure] at hn
    exact Or.inl hn
  rw [exchangeResume_of_not_abort _ _ ha2, advance_localStep_bind, simulateQ_bind] at hn
  obtain ⟨opens, -, hn⟩ := mem_setBind.1 hn
  rw [advance_require_bind] at hn
  split_ifs at hn with hreq
  swap
  · rw [simulateQ_pure, mem_setPure] at hn
    exact Or.inl hn
  right
  rw [advance_localStep_bind, simulateQ_bind] at hn
  obtain ⟨k, hk, hn⟩ := mem_setBind.1 hn
  rw [advance_localStep_bind, simulateQ_bind] at hn
  obtain ⟨shared, hshared, hn⟩ := mem_setBind.1 hn
  rw [advance_exchange_bind, simulateQ_pure, mem_setPure] at hn
  subst hn
  refine ⟨k, shared, hk, hshared, _, rfl, fun inbox3 next K hn hK => ?_⟩
  by_cases ha3 : (C.parties.any fun j => Msg.isAbort (inbox3 j)) = true
  · rw [advance_exchangeResume_abort _ _ ha3, simulateQ_pure, mem_setPure] at hn
    subst hn
    cases hK
  rw [exchangeResume_of_not_abort _ _ ha3, advance_require_bind] at hn
  split_ifs at hn with hreq3
  · rw [pure_bind, advance_run_pure, simulateQ_pure, mem_setPure] at hn
    subst hn
    refine ⟨(Option.some.inj hK).symm, fun j hj => ?_⟩
    simpa [echoOf] using hreq3 j hj
  · rw [simulateQ_pure, mem_setPure] at hn
    subst hn
    cases hK

end Steps

/-! ## The rounds with the answers of a cache -/

section Rounds

open ThresholdLeanXmss.Dkg

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]

variable (c : hs.QueryCache) (D : Coalition C) {α : Type}

/-- Each component of a possible joint result belongs to its own set of results. -/
theorem mem_sequenceFin_set {β : Type} :
    ∀ {n : ℕ} (X : Fin n → Set β) (f : Fin n → β), f ∈ OverPermutation.sequenceFin X → ∀ i, f i ∈ X i
  | 0, _, _, _, i => i.elim0
  | n + 1, X, f, h, i => by
    unfold OverPermutation.sequenceFin at h
    obtain ⟨head, hhead, h⟩ := mem_setBind.1 h
    obtain ⟨tail, htail, h⟩ := mem_setBind.1 h
    rw [mem_setPure] at h
    subst h
    cases i using Fin.cases with
    | zero => exact hhead
    | succ i => exact mem_sequenceFin_set (fun i : Fin n => X i.succ) tail htail i

/-- The next step of an honest operator in a round with the inbox `inbox`, with the answers of the
cache `c`. -/
def NextIn (inbox : Mail C E) : Step (StreamWorld hs C) C E RealSpec α →
    Step (StreamWorld hs C) C E RealSpec α → Prop
  | .wait _ resume, next => next ∈ simulateQ (cacheAnswer c) (advance (resume inbox))
  | .done out, next => next = .done out
  | .call _ _, next => next = .done none

/-- In a round with cache answers, honest operators receive each other's messages as sent. -/
theorem mem_stepRound (A : NetAdversary (StreamWorld hs C) C E) (state : A.State)
    (steps : C.Party → Step (StreamWorld hs C) C E RealSpec α)
    (y : A.State × (C.Party → Step (StreamWorld hs C) C E RealSpec α) ×
      (C.Party → C.Party → Option (Msg E)))
    (h : y ∈ stepRound (publicRoles.through (cacheAnswer c)) D A state steps) :
    ∀ j, j ∉ D.1 → NextIn c (roundInbox D y.2.2 steps j) (steps j) (y.2.1 j) := by
  unfold stepRound at h
  obtain ⟨x, -, h⟩ := mem_setBind.1 h
  obtain ⟨steps', hsteps, h⟩ := mem_setBind.1 h
  rw [mem_setPure] at h
  subst h
  intro j hj
  have hm := mem_sequenceFin_set _ steps' hsteps j
  rcases hs : steps j with out | ⟨outbox, resume⟩ | ⟨input, resume⟩
  · rw [hs] at hm
    exact hm
  · rw [hs] at hm
    simp only [hj, ↓reduceIte] at hm
    exact hm
  · rw [hs] at hm
    exact hm

/-- With a round available, execution returns the finished outputs or continues after a network
round. -/
theorem mem_executeRounds_succ (A : NetAdversary (StreamWorld hs C) C E) (fuel : ℕ)
    (state : A.State) (steps : C.Party → Step (StreamWorld hs C) C E RealSpec α)
    (out : A.State × (C.Party → Option α))
    (h : out ∈ executeRounds (publicRoles.through (cacheAnswer c)) D A (fuel + 1) state steps) :
    ((∀ i, i ∉ D.1 → (steps i).isDone) ∧ out = (state, fun i => (steps i).output)) ∨
      ∃ y ∈ stepRound (publicRoles.through (cacheAnswer c)) D A state steps,
        out ∈ executeRounds (publicRoles.through (cacheAnswer c)) D A fuel y.1 y.2.1 := by
  rw [executeRounds] at h
  split_ifs at h with hd
  · exact Or.inl ⟨hd, h⟩
  · obtain ⟨y, hy, h⟩ := mem_setBind.1 h
    exact Or.inr ⟨y, hy, h⟩

/-- With no rounds left, execution returns the current state and outputs. -/
theorem mem_executeRounds_zero (A : NetAdversary (StreamWorld hs C) C E)
    (state : A.State) (steps : C.Party → Step (StreamWorld hs C) C E RealSpec α)
    (out : A.State × (C.Party → Option α))
    (h : out ∈ executeRounds (publicRoles.through (cacheAnswer c)) D A 0 state steps) :
    out = (state, fun i => (steps i).output) := h

end Rounds

/-! ## The trace of the seed generation -/

section Trace

open ThresholdLeanXmss.Dkg

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]

variable (hash : Hash C (OracleComp (unifSpec + StreamWorld hs C))) (c : hs.QueryCache)
  (D : Coalition C)

/-- The keys of operator `x` come from its view, and its shared hashes from its keys. -/
def Derived (x : C.Party) (own : Parts C) (inbox : Mail C E)
    (k : Seed × (C.Term → Seed) × (C.Party → Seed)) (shared : List Seed) : Prop :=
  k ∈ simulateQ (cacheAnswer c) (deriveKeys hash .seedGen x (viewOf x own inbox)) ∧
    shared ∈ simulateQ (cacheAnswer c) (C.parties.mapM fun j =>
      hash.sharedKeys .seedGen ((sharedTerms x j).map k.2.1))

/-- The trace of an operator that keeps keys records its reveals, its echoes, the keys from its
view and its received echoes. -/
private theorem stage_chain (x : C.Party) (s0 s1 s2 s3 : Step (StreamWorld hs C) C E RealSpec (Tsig.Keys C))
    (in1 in2 in3 : Mail C E) (h0 : ∃ own, CommitStage hash c x own s0) (h1 : NextIn c in1 s0 s1)
    (h2 : NextIn c in2 s1 s2) (h3 : NextIn c in3 s2 s3) {K : Tsig.Keys C} (hK : s3.output = some K) :
    ∃ own k shared,
      s1.delivered = (fun j => if j = x then none else some (.hashes (revealTo .seedGen own x j))) ∧
      s2.delivered = (fun j => if j = x then none else some (.hashes (echoOf .seedGen k shared j))) ∧
      Derived hash c x own in2 k shared ∧ K = keysOf k ∧
      ∀ j, j ≠ x → Msg.hashesOf (in3 j) = echoOf .seedGen k shared j := by
  obtain ⟨own, outbox, resume, rfl, hc⟩ := h0
  rcases hc in1 s1 h1 with rfl | ⟨resume1, rfl, hr⟩
  · cases h2
    cases h3
    cases hK
  rcases hr in2 s2 h2 with rfl | ⟨k, shared, hk, hshared, resume2, rfl, he⟩
  · cases h3
    cases hK
  obtain ⟨hKk, hecho⟩ := he in3 s3 K h3 hK
  exact ⟨own, k, shared, rfl, rfl, ⟨hk, hshared⟩, hKk, hecho⟩

private theorem commitStage_output {x : C.Party} {own : Parts C}
    {s0 : Step (StreamWorld hs C) C E RealSpec (Tsig.Keys C)} (h : CommitStage hash c x own s0) :
    s0.output = none := by
  obtain ⟨_, _, rfl, _⟩ := h
  rfl

private theorem stage_output_one (x : C.Party) (s0 s1 : Step (StreamWorld hs C) C E RealSpec (Tsig.Keys C))
    (in1 : Mail C E) (h0 : ∃ own, CommitStage hash c x own s0) (h1 : NextIn c in1 s0 s1) :
    s1.output = none := by
  obtain ⟨own, outbox, resume, rfl, hc⟩ := h0
  rcases hc in1 s1 h1 with rfl | ⟨resume1, rfl, _⟩ <;> rfl

private theorem stage_output_two (x : C.Party) (s0 s1 s2 : Step (StreamWorld hs C) C E RealSpec (Tsig.Keys C))
    (in1 in2 : Mail C E) (h0 : ∃ own, CommitStage hash c x own s0) (h1 : NextIn c in1 s0 s1)
    (h2 : NextIn c in2 s1 s2) : s2.output = none := by
  obtain ⟨own, outbox, resume, rfl, hc⟩ := h0
  rcases hc in1 s1 h1 with rfl | ⟨resume1, rfl, hr⟩
  · cases h2
    rfl
  rcases hr in2 s2 h2 with rfl | ⟨k, shared, _, _, resume2, rfl, _⟩ <;> rfl

/-- A wait step with the outbox of operator `x` delivers its message to each other operator. -/
private theorem hashesOf_delivered {x j : C.Party} (hxj : j ≠ x)
    {s : Step (StreamWorld hs C) C E RealSpec (Tsig.Keys C)} {msg : C.Party → List Seed}
    (h : s.delivered = fun j => if j = x then none else some (.hashes (msg j))) :
    Msg.hashesOf (s.delivered j) = msg j := by
  rw [h]
  simp only [hxj, ↓reduceIte]
  rfl

/-- Honest operators that keep keys derive them from their own views, receive each other's reveals
as sent and agree on the exchanged echoes. -/
theorem executePhase_seedGen_pair (A : NetAdversary (StreamWorld hs C) C E) (state : A.State)
    (out : A.State × (C.Party → Option (Tsig.Keys C)))
    (h : out ∈ executePhase (publicRoles.through (cacheAnswer c)) D A setupRounds state
      fun x => (seedGen hash x : PartyM (StreamWorld hs C) C E RealSpec (Tsig.Keys C)))
    {i j : C.Party} (hi : i ∉ D.1) (hj : j ∉ D.1) (hij : i ≠ j) {Ki Kj : Tsig.Keys C}
    (hKi : out.2 i = some Ki) (hKj : out.2 j = some Kj) :
    ∃ (own : C.Party → Parts C) (inbox : C.Party → Mail C E)
      (k : C.Party → Seed × (C.Term → Seed) × (C.Party → Seed)) (shared : C.Party → List Seed),
      Derived hash c i (own i) (inbox i) (k i) (shared i) ∧
      Derived hash c j (own j) (inbox j) (k j) (shared j) ∧
      Ki = keysOf (k i) ∧ Kj = keysOf (k j) ∧
      Msg.hashesOf (inbox i j) = revealTo .seedGen (own j) j i ∧
      Msg.hashesOf (inbox j i) = revealTo .seedGen (own i) i j ∧
      echoOf .seedGen (k j) (shared j) i = echoOf .seedGen (k i) (shared i) j := by
  unfold executePhase startSteps at h
  obtain ⟨s0, hs0, h⟩ := mem_setBind.1 h
  have h0 : ∀ x, x ∉ D.1 → ∃ own, CommitStage hash c x own (s0 x) := fun x hx => by
    have hm := mem_sequenceFin_set _ s0 hs0 x
    simp only [hx, ↓reduceIte] at hm
    exact seedGen_commitStage hash c x _ hm
  rcases mem_executeRounds_succ c D A 2 state s0 out h with ⟨-, rfl⟩ | ⟨y1, hy1, h⟩
  · change (s0 i).output = some Ki at hKi
    rw [commitStage_output hash c (h0 i hi).choose_spec] at hKi
    cases hKi
  have h1 := mem_stepRound c D A state s0 y1 hy1
  rcases mem_executeRounds_succ c D A 1 y1.1 y1.2.1 out h with ⟨-, rfl⟩ | ⟨y2, hy2, h⟩
  · change (y1.2.1 i).output = some Ki at hKi
    rw [stage_output_one hash c i _ _ _ (h0 i hi) (h1 i hi)] at hKi
    cases hKi
  have h2 := mem_stepRound c D A y1.1 y1.2.1 y2 hy2
  rcases mem_executeRounds_succ c D A 0 y2.1 y2.2.1 out h with ⟨-, rfl⟩ | ⟨y3, hy3, h⟩
  · change (y2.2.1 i).output = some Ki at hKi
    rw [stage_output_two hash c i _ _ _ _ _ (h0 i hi) (h1 i hi) (h2 i hi)] at hKi
    cases hKi
  have h3 := mem_stepRound c D A y2.1 y2.2.1 y3 hy3
  rw [mem_executeRounds_zero c D A y3.1 y3.2.1 out h] at hKi hKj
  change (y3.2.1 i).output = some Ki at hKi
  change (y3.2.1 j).output = some Kj at hKj
  obtain ⟨own_i, k_i, shared_i, rev_i, echo_i, der_i, eq_i, recv_i⟩ :=
    stage_chain hash c i _ _ _ _ _ _ _ (h0 i hi) (h1 i hi) (h2 i hi) (h3 i hi) hKi
  obtain ⟨own_j, k_j, shared_j, rev_j, echo_j, der_j, eq_j, recv_j⟩ :=
    stage_chain hash c j _ _ _ _ _ _ _ (h0 j hj) (h1 j hj) (h2 j hj) (h3 j hj) hKj
  classical
  refine ⟨fun x => if x = i then own_i else own_j,
    fun x => if x = i then roundInbox D y2.2.2 y1.2.1 i else roundInbox D y2.2.2 y1.2.1 j,
    fun x => if x = i then k_i else k_j, fun x => if x = i then shared_i else shared_j, ?_⟩
  simp only [↓reduceIte, Ne.symm hij]
  refine ⟨der_i, der_j, eq_i, eq_j, ?_, ?_, ?_⟩
  · simp only [roundInbox, hj, ↓reduceIte]
    exact hashesOf_delivered hij rev_j
  · simp only [roundInbox, hi, ↓reduceIte]
    exact hashesOf_delivered (Ne.symm hij) rev_i
  · have e := recv_i j (Ne.symm hij)
    simp only [roundInbox, hj, ↓reduceIte] at e
    rw [← e]
    exact (hashesOf_delivered hij echo_j).symm

end Trace

/-! ## The agreement of the honest keys -/

section Agree

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- An entry of a result of `mapM` with the answers of a cache is a result of its call. -/
theorem mem_mapM_getD {β γ : Type} (c : hs.QueryCache)
    (f : β → OracleComp (unifSpec + StreamWorld hs C) γ) :
    ∀ (l : List β) (r : List γ), r ∈ simulateQ (cacheAnswer c) (l.mapM f) →
      ∀ (n : ℕ) (hn : n < l.length) (d : γ), r.getD n d ∈ simulateQ (cacheAnswer c) (f l[n])
  | [], _, _, n, hn, _ => absurd hn (by simp)
  | a :: l, r, h, n, hn, d => by
    rw [List.mapM_cons, simulateQ_bind] at h
    obtain ⟨b, hb, h⟩ := mem_setBind.1 h
    rw [simulateQ_bind] at h
    obtain ⟨bs, hbs, h⟩ := mem_setBind.1 h
    rw [simulateQ_pure, mem_setPure] at h
    subst h
    cases n with
    | zero => exact hb
    | succ n => exact mem_mapM_getD c f l bs hbs n (by simpa using hn) d

/-- The entry of operator `j` in a list over all operators. -/
theorem parties_getElem (j : C.Party) :
    C.parties[j.val]'(by simp [Committee.parties]) = j := by
  simp [Committee.parties]

/-- Operators `i` and `j` share the terms that `j` and `i` share. -/
theorem sharedTerms_comm (i j : C.Party) : sharedTerms i j = sharedTerms j i := by
  unfold sharedTerms
  exact List.filter_congr fun T _ => by simp only [and_comm]

variable (aes : Aes) (D : Coalition C) (c : HashSpec.QueryCache)

/-- A hash call of the byte oracle with the answers of a cache reads the cached answer. -/
theorem mem_liftStreams_query (b : HashInput) (y : Seed)
    (h : y ∈ simulateQ (cacheAnswer (C := C) c) (Dkg.liftStreams (C := C)
      ((fun v => Lanes4.read ⟨(digestEquiv v).toArray⟩ 0) <$>
        (query (spec := unifSpec + HashSpec) (.inr b) : OracleComp (unifSpec + HashSpec) _)))) :
    ∃ v, c b = some v ∧ Lanes4.read ⟨(digestEquiv v).toArray⟩ 0 = y := by
  have e : Dkg.liftStreams (C := C) ((fun v => Lanes4.read ⟨(digestEquiv v).toArray⟩ 0) <$>
      (query (spec := unifSpec + HashSpec) (.inr b) : OracleComp (unifSpec + HashSpec) _)) =
      liftM (OracleSpec.query (spec := unifSpec + StreamWorld HashSpec C) (.inr (.inl b))) >>=
        fun v => pure (Lanes4.read ⟨(digestEquiv v).toArray⟩ 0) := rfl
  rw [e, simulateQ_bind, simulateQ_query] at h
  obtain ⟨v, hv, h⟩ := mem_setBind.1 h
  simp only [OracleQuery.cont_query, OracleQuery.input_query, id_map] at hv
  rw [simulateQ_pure, mem_setPure] at h
  exact ⟨v, hv, h.symm⟩

private theorem mem_sharedKeys (phase : Phase) (keys : List Seed) (y : Seed)
    (h : y ∈ simulateQ (cacheAnswer (C := C) c)
      ((hiddenHash (romHash C aes) D).sharedKeys phase keys)) :
    ∃ v, c (sharedKeysBytes phase keys) = some v ∧ Lanes4.read ⟨(digestEquiv v).toArray⟩ 0 = y :=
  mem_liftStreams_query c _ y h

/-- The cache contains the digest from which the operator derives the seed. -/
theorem mem_derive (phase : Phase) (kind : KeyKind) (parts : List Seed) (y : Seed)
    (h : y ∈ simulateQ (cacheAnswer (C := C) c)
      ((hiddenHash (romHash C aes) D).derive phase kind parts)) :
    ∃ v, c (deriveBytes phase kind parts) = some v ∧ Lanes4.read ⟨(digestEquiv v).toArray⟩ 0 = y :=
  mem_liftStreams_query c _ y h

/-- The hash of the shared keys of operator `i` for operator `j` reads a cached cell of the shared
keys. -/
theorem shared_cached {i : C.Party} (k : Seed × (C.Term → Seed) × (C.Party → Seed))
    (shared : List Seed)
    (h : shared ∈ simulateQ (cacheAnswer (C := C) c) (C.parties.mapM fun x =>
      (hiddenHash (romHash C aes) D).sharedKeys .seedGen ((sharedTerms i x).map k.2.1)))
    (j : C.Party) :
    ∃ v, c (sharedKeysBytes .seedGen ((sharedTerms i j).map k.2.1)) = some v ∧
      Lanes4.read ⟨(digestEquiv v).toArray⟩ 0 = shared.getD j.val zeroSeed := by
  have hm := mem_mapM_getD c _ C.parties shared h j.val (by simp [Committee.parties]) zeroSeed
  rw [parties_getElem] at hm
  exact mem_sharedKeys aes D c _ _ _ hm

/-- Two cached cells of the shared keys with one answer and two different key lists are a
collision of the cells of the shared keys. -/
theorem sharedKeys_collision {L L' : List Seed} {v v' : HashOutput} (hne : L ≠ L')
    (hv : c (sharedKeysBytes .seedGen L) = some v) (hv' : c (sharedKeysBytes .seedGen L') = some v')
    (same : v = v') : CacheHasCollision (regionCache SharedKeysCell c) := by
  refine ⟨sharedKeysBytes .seedGen L, sharedKeysBytes .seedGen L', v, v',
    fun e => hne (sharedKeysBytes_inj e).2, ?_, ?_, heq_of_eq same⟩
  · have hL : SharedKeysCell (sharedKeysBytes .seedGen L) := ⟨L, rfl⟩
    simp only [regionCache, QueryCache.ofFn_apply, hL, ↓reduceIte, hv]
  · have hL' : SharedKeysCell (sharedKeysBytes .seedGen L') := ⟨L', rfl⟩
    simp only [regionCache, QueryCache.ofFn_apply, hL', ↓reduceIte, hv']

/-- The pair key of operator `i` for operator `j` reads the cached derived pair key of the parts of
the pair in the view. -/
theorem pair_cached {i : C.Party} (view : C.Party → Parts C)
    (k : Seed × (C.Term → Seed) × (C.Party → Seed))
    (h : k ∈ simulateQ (cacheAnswer (C := C) c)
      (deriveKeys (hiddenHash (romHash C aes) D) .seedGen i view)) (j : C.Party) (hij : j ≠ i) :
    ∃ v, c (deriveBytes .seedGen .pair
        [(view (C.pairOf i j (Ne.symm hij)).1.1).pair (C.pairOf i j (Ne.symm hij)).1.2,
          (view (C.pairOf i j (Ne.symm hij)).1.2).pair (C.pairOf i j (Ne.symm hij)).1.1]) = some v ∧
      Lanes4.read ⟨(digestEquiv v).toArray⟩ 0 = k.2.2 j := by
  unfold deriveKeys at h
  dsimp only at h
  split_ifs at h with hp
  swap
  · exact absurd rfl hp
  rw [simulateQ_bind] at h
  obtain ⟨parameter, -, h⟩ := mem_setBind.1 h
  rw [simulateQ_bind] at h
  obtain ⟨term, -, h⟩ := mem_setBind.1 h
  rw [simulateQ_bind] at h
  obtain ⟨pair, hpair, h⟩ := mem_setBind.1 h
  rw [simulateQ_pure, mem_setPure] at h
  subst h
  have hm := mem_mapM_getD c _ C.parties pair hpair j.val (by simp [Committee.parties]) zeroSeed
  rw [parties_getElem] at hm
  simp only [hij, ↓reduceDIte] at hm
  exact mem_derive aes D c _ _ _ _ hm

/-- The pair part that operator `i` reads from the reveal of operator `j`. -/
theorem readReveal_pair (own : Parts C) (i j x : C.Party) :
    (readReveal .seedGen (revealTo .seedGen own j i) i j).pair x = own.pair i := by
  simp only [readReveal, revealTo, ↓reduceIte, List.getD_eq_getElem?_getD, List.cons_append]
  rw [Nat.add_comm 1, List.getElem?_cons_succ, List.getElem?_append_right (by simp)]
  simp

/-- Two honest operators that received the reveals of each other derive their pair key from one
input. -/
theorem pairInput_eq (own_i own_j : Parts C) (inbox_i inbox_j : Mail C E) {i j : C.Party}
    (hij : j ≠ i) (hi : Msg.hashesOf (inbox_i j) = revealTo .seedGen own_j j i)
    (hj : Msg.hashesOf (inbox_j i) = revealTo .seedGen own_i i j) :
    [(viewOf i own_i inbox_i (C.pairOf i j (Ne.symm hij)).1.1).pair (C.pairOf i j (Ne.symm hij)).1.2,
      (viewOf i own_i inbox_i (C.pairOf i j (Ne.symm hij)).1.2).pair (C.pairOf i j (Ne.symm hij)).1.1] =
    [(viewOf j own_j inbox_j (C.pairOf j i hij).1.1).pair (C.pairOf j i hij).1.2,
      (viewOf j own_j inbox_j (C.pairOf j i hij).1.2).pair (C.pairOf j i hij).1.1] := by
  have vii : ∀ x, (viewOf i own_i inbox_i i).pair x = own_i.pair x := fun x => by
    simp only [viewOf, ↓reduceIte]
  have vjj : ∀ x, (viewOf j own_j inbox_j j).pair x = own_j.pair x := fun x => by
    simp only [viewOf, ↓reduceIte]
  have vij : ∀ x, (viewOf i own_i inbox_i j).pair x = own_j.pair i := fun x => by
    simp only [viewOf, hij, ↓reduceIte, hi]
    exact readReveal_pair own_j i j x
  have vji : ∀ x, (viewOf j own_j inbox_j i).pair x = own_i.pair j := fun x => by
    simp only [viewOf, Ne.symm hij, ↓reduceIte, hj]
    exact readReveal_pair own_i j i x
  rcases lt_or_gt_of_ne (Ne.symm hij) with hlt | hgt
  · have e1 : C.pairOf i j (Ne.symm hij) = ⟨(i, j), hlt⟩ := by simp [Committee.pairOf, hlt]
    have e2 : C.pairOf j i hij = ⟨(i, j), hlt⟩ := by
      simp [Committee.pairOf, not_lt.mpr hlt.le]
    rw [e1, e2]
    simp only [vii, vjj, vij, vji]
  · have e1 : C.pairOf i j (Ne.symm hij) = ⟨(j, i), hgt⟩ := by
      simp [Committee.pairOf, not_lt.mpr hgt.le]
    have e2 : C.pairOf j i hij = ⟨(j, i), hgt⟩ := by simp [Committee.pairOf, hgt]
    rw [e1, e2]
    simp only [vii, vjj, vij, vji]

end Agree

/-- With the answers of a cache, the honest keys after the seed phase differ only after a
collision of the cells of the shared keys in that cache. -/
private theorem seedPhase_agree (aes : Aes) (D : Coalition C) (A : NetAdversary (StreamWorld HashSpec C) C E)
    (c : HashSpec.QueryCache) (y : A.State × (C.Party → Option (Tsig.Keys C)) × Bool)
    (hc : y ∈ simulateQ (cacheAnswer c) (seedPhase (hiddenHash (romHash C aes) D) D A))
    (hd : seedsDiffer D (committed y.2.2 y.2.1) = true) :
    CacheHasCollision (regionCache SharedKeysCell c) := by
  unfold seedPhase at hc
  rw [simulateQ_bind] at hc
  obtain ⟨st0, -, hc⟩ := mem_setBind.1 hc
  rw [simulateQ_bind, ThresholdLeanXmss.Dkg.simulateQ_executePhase] at hc
  obtain ⟨⟨st1, keys⟩, hphase, hc⟩ := mem_setBind.1 hc
  rw [simulateQ_bind] at hc
  obtain ⟨⟨st2, ok⟩, -, hc⟩ := mem_setBind.1 hc
  rw [simulateQ_pure, mem_setPure] at hc
  rw [hc] at hd
  unfold seedsDiffer at hd
  rw [decide_eq_true_eq] at hd
  obtain ⟨i, j, ki, kj, hi, hj, hki, hkj, hdiff⟩ := hd
  have hki' : keys i = some ki := by
    unfold committed at hki
    split_ifs at hki
    exact hki
  have hkj' : keys j = some kj := by
    unfold committed at hkj
    split_ifs at hkj
    exact hkj
  by_cases hij : i = j
  · subst hij
    rw [hki'] at hkj'
    obtain rfl := Option.some.inj hkj'
    rcases hdiff with h | ⟨T, _, _, h⟩ | ⟨h, _⟩ <;> exact absurd rfl h
  obtain ⟨own, inbox, k, shared, der_i, der_j, eq_i, eq_j, rev_i, rev_j, echo⟩ :=
    executePhase_seedGen_pair (hiddenHash (romHash C aes) D) c D A st0 (st1, keys)
      hphase hi hj hij hki' hkj'
  simp only [echoOf, ↓reduceIte, List.cons_append, List.nil_append, List.cons.injEq, and_true] at echo
  subst eq_i eq_j
  rcases hdiff with hpar | ⟨T, hTi, hTj, hseed⟩ | ⟨-, hpair⟩
  · exact absurd (by simp only [keysOf, echo.1]) hpar
  · obtain ⟨v, hv, ev⟩ := shared_cached aes D c (k i) (shared i) der_i.2 j
    obtain ⟨v', hv', ev'⟩ := shared_cached aes D c (k j) (shared j) der_j.2 i
    have same : v = v' := read_digestEquiv_injective (ev.trans (echo.2.symm.trans ev'.symm))
    refine sharedKeys_collision c (fun hL => hseed ?_) hv hv' same
    have mem : T ∈ sharedTerms i j := by
      simp [sharedTerms, Committee.terms, hTi, hTj]
    rw [sharedTerms_comm j i] at hL
    exact (List.map_eq_map_iff.1 hL) T mem
  · obtain ⟨v, hv, ev⟩ := pair_cached aes D c _ (k i) der_i.1 j (Ne.symm hij)
    obtain ⟨v', hv', ev'⟩ := pair_cached aes D c _ (k j) der_j.1 i hij
    rw [pairInput_eq (own i) (own j) (inbox i) (inbox j) (Ne.symm hij) rev_i rev_j, hv'] at hv
    obtain rfl := Option.some.inj hv
    exact absurd (ev.symm.trans ev') hpair

/-- **Honest keys differ only after a collision of the shared keys.** -/
private theorem seedPhaseCollides (aes : Aes) : SeedPhaseCollides C E aes :=
  fun D net w z hz hd => seedPhase_agree aes D (liftNet net) z.2.1 z.1
    (run_cacheAnswer _ w z hz z.2.1 le_rfl) hd

/-- Consistent seeds after the seed generation. -/
theorem seedPhaseConsistent (aes : Aes) (Th : HashInput → HashOutput) :
    SeedPhaseConsistent C E aes Th :=
  seedPhaseConsistent_of_collides aes Th (seedPhaseCollides aes)

end ThresholdLeanXmss.Mpc
