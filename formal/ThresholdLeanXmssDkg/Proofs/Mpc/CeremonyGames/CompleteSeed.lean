module

public import ThresholdLeanXmssDkg.Proofs.Mpc.CeremonyGames.Complete
public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.SeedPhaseIdeal

/-!
# Honest seed generation

With an empty coalition and an honest network, the commit, reveal and echo rounds give every
operator consistent keys and preserve the stream cache.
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
open OracleComp OracleSpec

variable {C : Committee} {E : Type}

section Stages

attribute [local instance] Set.monad

variable (aes : Aes) (D : Coalition C) (c : HashSpec.QueryCache)

/-- A hash call of the byte oracle with the answers of a cache has one answer. -/
private theorem liftStreams_query_unique {b : HashInput} {y y' : Seed}
    (h : y ∈ simulateQ (cacheAnswer (C := C) c) (Dkg.liftStreams (C := C)
      ((fun v => Lanes4.read ⟨(digestEquiv v).toArray⟩ 0) <$>
        (query (spec := unifSpec + HashSpec) (.inr b) : OracleComp (unifSpec + HashSpec) _))))
    (h' : y' ∈ simulateQ (cacheAnswer (C := C) c) (Dkg.liftStreams (C := C)
      ((fun v => Lanes4.read ⟨(digestEquiv v).toArray⟩ 0) <$>
        (query (spec := unifSpec + HashSpec) (.inr b) : OracleComp (unifSpec + HashSpec) _)))) :
    y = y' := by
  obtain ⟨v, hv, rfl⟩ := mem_liftStreams_query c b y h
  obtain ⟨v', hv', rfl⟩ := mem_liftStreams_query c b y' h'
  rw [hv] at hv'
  cases hv'
  rfl

/-- A commitment with the answers of a cache has one value. -/
private theorem commit_unique (phase : Phase) (i j : C.Party) (reveal : List Seed) {y y' : Seed}
    (h : y ∈ simulateQ (cacheAnswer (C := C) c)
      ((hiddenHash (romHash C aes) D).commit phase i j reveal))
    (h' : y' ∈ simulateQ (cacheAnswer (C := C) c)
      ((hiddenHash (romHash C aes) D).commit phase i j reveal)) : y = y' :=
  liftStreams_query_unique c h h'

/-- The step of operator `i` before the echo round. It sends `echoOf`, and it keeps `keysOf k`
when no message aborts and each echo matches. -/
def LiveEcho (i : C.Party) (k : Seed × (C.Term → Seed) × (C.Party → Seed)) (shared : List Seed)
    (step : Step (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C)) : Prop :=
  ∃ resume, step = .wait (fun j => if j = i then none else some (.hashes (echoOf .seedGen k shared j)))
      resume ∧
    ∀ inbox next, next ∈ simulateQ (cacheAnswer c) (advance (resume inbox)) → ¬ Aborts inbox →
      (∀ j, j ≠ i → Msg.hashesOf (inbox j) = echoOf .seedGen k shared j) → next = .done (some (keysOf k))

/-- The step of operator `i` before the reveal round, after the commit inbox `committed`. It sends
its reveals, and it derives its keys when no message aborts and each reveal opens its commitment. -/
def LiveReveal (i : C.Party) (own : Parts C) (committed : Mail C E)
    (step : Step (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C)) : Prop :=
  ∃ resume, step = .wait (fun j => if j = i then none else some (.hashes (revealTo .seedGen own i j)))
      resume ∧
    ∀ inbox next, next ∈ simulateQ (cacheAnswer c) (advance (resume inbox)) → ¬ Aborts inbox →
      (∀ j, j ≠ i → (Msg.hashesOf (inbox j)).length = (revealTo .seedGen own j i).length ∧
        ∀ o ∈ simulateQ (cacheAnswer c) ((hiddenHash (romHash C aes) D).commit .seedGen j i
          (Msg.hashesOf (inbox j))), [o] = Msg.hashesOf (committed j)) →
      ∃ k shared, Derived (hiddenHash (romHash C aes) D) c i own inbox k shared ∧
        LiveEcho c i k shared next

/-- The step of operator `i` before the commit round. It sends its commitments `cs`, and it goes to
the reveal round when no message aborts. -/
def LiveCommit (i : C.Party) (own : Parts C) (cs : List Seed)
    (step : Step (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C)) : Prop :=
  cs ∈ simulateQ (cacheAnswer c) (C.parties.mapM fun j =>
      (hiddenHash (romHash C aes) D).commit .seedGen i j (revealTo .seedGen own i j)) ∧
    ∃ resume, step = .wait (fun j => if j = i then none else some (.hashes [cs.getD j.val zeroSeed]))
      resume ∧
    ∀ inbox next, next ∈ simulateQ (cacheAnswer c) (advance (resume inbox)) → ¬ Aborts inbox →
      LiveReveal aes D c i own inbox next

/-- The first step of the seed generation of an operator with the parts `own`, with the answers of a
cache. -/
theorem seedGenWith_liveCommit (i : C.Party) (own : Parts C)
    (step : Step (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C))
    (h : step ∈ simulateQ (cacheAnswer c)
      (advance (seedGenWith (hiddenHash (romHash C aes) D) i own).run)) :
    ∃ cs, LiveCommit aes D c i own cs step := by
  unfold seedGenWith commitRevealEcho at h
  simp only [bind_assoc] at h
  rw [advance_localStep_bind, simulateQ_bind] at h
  obtain ⟨cs, hcs, h⟩ := mem_setBind.1 h
  rw [advance_exchange_bind, simulateQ_pure, mem_setPure] at h
  subst h
  refine ⟨cs, hcs, _, rfl, fun committed next hn ha => ?_⟩
  rw [exchangeResume_of_not_abort _ _ ha, advance_exchange_bind, simulateQ_pure, mem_setPure] at hn
  subst hn
  refine ⟨_, rfl, fun revealed next hn ha2 hpre => ?_⟩
  rw [exchangeResume_of_not_abort _ _ ha2, advance_localStep_bind, simulateQ_bind] at hn
  obtain ⟨opens, hopens, hn⟩ := mem_setBind.1 hn
  rw [advance_require_bind] at hn
  split_ifs at hn with hreq
  swap
  · refine absurd (fun j hj => ⟨(hpre j hj).1, ?_⟩) hreq
    have hm := mem_mapM_getD c _ C.parties opens hopens j.val (by simp [Committee.parties]) zeroSeed
    rw [parties_getElem] at hm
    exact (hpre j hj).2 _ hm
  rw [advance_localStep_bind, simulateQ_bind] at hn
  obtain ⟨k, hk, hn⟩ := mem_setBind.1 hn
  rw [advance_localStep_bind, simulateQ_bind] at hn
  obtain ⟨shared, hshared, hn⟩ := mem_setBind.1 hn
  rw [advance_exchange_bind, simulateQ_pure, mem_setPure] at hn
  subst hn
  refine ⟨k, shared, ⟨hk, hshared⟩, _, rfl, fun received next hn ha3 hecho => ?_⟩
  rw [exchangeResume_of_not_abort _ _ ha3, advance_require_bind] at hn
  split_ifs at hn with hreq3
  · rw [pure_bind, advance_run_pure, simulateQ_pure, mem_setPure] at hn
    exact hn
  · exact absurd (fun j hj => by simpa [echoOf] using hecho j hj) hreq3

/-- The first step of the seed generation of an operator, with the answers of a cache. -/
private theorem seedGen_liveCommit (i : C.Party)
    (step : Step (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C))
    (h : step ∈ simulateQ (cacheAnswer c) (advance (seedGen (hiddenHash (romHash C aes) D) i).run)) :
    ∃ own cs, LiveCommit aes D c i own cs step := by
  unfold seedGen at h
  rw [advance_localStep_bind, simulateQ_bind] at h
  obtain ⟨own, -, h⟩ := mem_setBind.1 h
  exact ⟨own, seedGenWith_liveCommit aes D c i own step h⟩

end Stages

section Agree

attribute [local instance] Classical.propDecidable Set.monad

variable (aes : Aes) (D : Coalition C) (c : HashSpec.QueryCache)

/-- The parameter of `deriveKeys` with the answers of a cache reads the cached parameter cell. -/
theorem parameter_cached {i : C.Party} (view : C.Party → Parts C)
    (k : Seed × (C.Term → Seed) × (C.Party → Seed))
    (h : k ∈ simulateQ (cacheAnswer (C := C) c)
      (deriveKeys (hiddenHash (romHash C aes) D) .seedGen i view)) :
    ∃ v, c (deriveBytes .seedGen .parameter (C.parties.map fun j => (view j).parameter)) = some v ∧
      Lanes4.read ⟨(digestEquiv v).toArray⟩ 0 = k.1 := by
  unfold deriveKeys at h
  dsimp only at h
  split_ifs at h with hp
  swap
  · exact absurd rfl hp
  rw [simulateQ_bind] at h
  obtain ⟨parameter, hparameter, h⟩ := mem_setBind.1 h
  rw [simulateQ_bind] at h
  obtain ⟨term, -, h⟩ := mem_setBind.1 h
  rw [simulateQ_bind] at h
  obtain ⟨pair, -, h⟩ := mem_setBind.1 h
  rw [simulateQ_pure, mem_setPure] at h
  subst h
  exact mem_derive aes D c _ _ _ _ hparameter

/-- The seed of a held term of `deriveKeys` with the answers of a cache reads the cached term
cell. -/
theorem term_cached {i : C.Party} (view : C.Party → Parts C)
    (k : Seed × (C.Term → Seed) × (C.Party → Seed))
    (h : k ∈ simulateQ (cacheAnswer (C := C) c)
      (deriveKeys (hiddenHash (romHash C aes) D) .seedGen i view)) {T : C.Term}
    (hT : i ∈ C.holders T) :
    ∃ v, c (deriveBytes .seedGen .term
        ((C.parties.filter (· ∈ C.holders T)).map fun j => (view j).term T)) = some v ∧
      Lanes4.read ⟨(digestEquiv v).toArray⟩ 0 = k.2.1 T := by
  unfold deriveKeys at h
  dsimp only at h
  split_ifs at h with hp
  swap
  · exact absurd rfl hp
  rw [simulateQ_bind] at h
  obtain ⟨parameter, -, h⟩ := mem_setBind.1 h
  rw [simulateQ_bind] at h
  obtain ⟨term, hterm, h⟩ := mem_setBind.1 h
  rw [simulateQ_bind] at h
  obtain ⟨pair, -, h⟩ := mem_setBind.1 h
  rw [simulateQ_pure, mem_setPure] at h
  subst h
  have mem : T ∈ C.terms := by simp [Committee.terms]
  have hm := mem_mapM_getD c _ C.terms term hterm (C.terms.idxOf T)
    (List.idxOf_lt_length_of_mem mem) zeroSeed
  rw [List.getElem_idxOf] at hm
  simp only [hT, ↓reduceIte] at hm
  exact mem_derive aes D c _ _ _ _ hm

/-- Two derivations of the parameter from views with one parameter part of each operator agree. -/
private theorem parameter_eq {i i' : C.Party} (view view' : C.Party → Parts C)
    (k k' : Seed × (C.Term → Seed) × (C.Party → Seed))
    (h : k ∈ simulateQ (cacheAnswer (C := C) c)
      (deriveKeys (hiddenHash (romHash C aes) D) .seedGen i view))
    (h' : k' ∈ simulateQ (cacheAnswer (C := C) c)
      (deriveKeys (hiddenHash (romHash C aes) D) .seedGen i' view'))
    (hv : ∀ j, (view j).parameter = (view' j).parameter) : k.1 = k'.1 := by
  obtain ⟨v, hc, e⟩ := parameter_cached aes D c view k h
  obtain ⟨v', hc', e'⟩ := parameter_cached aes D c view' k' h'
  rw [List.map_congr_left (g := fun j => (view' j).parameter) fun j _ => hv j] at hc
  rw [hc] at hc'
  cases hc'
  rw [← e, ← e']

/-- Two derivations of the seed of a term that both operators hold, from views with one part of
each holder, agree. -/
private theorem term_eq {i i' : C.Party} (view view' : C.Party → Parts C)
    (k k' : Seed × (C.Term → Seed) × (C.Party → Seed))
    (h : k ∈ simulateQ (cacheAnswer (C := C) c)
      (deriveKeys (hiddenHash (romHash C aes) D) .seedGen i view))
    (h' : k' ∈ simulateQ (cacheAnswer (C := C) c)
      (deriveKeys (hiddenHash (romHash C aes) D) .seedGen i' view'))
    {T : C.Term} (hT : i ∈ C.holders T) (hT' : i' ∈ C.holders T)
    (hv : ∀ j, j ∈ C.holders T → (view j).term T = (view' j).term T) : k.2.1 T = k'.2.1 T := by
  obtain ⟨v, hc, e⟩ := term_cached aes D c view k h hT
  obtain ⟨v', hc', e'⟩ := term_cached aes D c view' k' h' hT'
  rw [List.map_congr_left (g := fun j => (view' j).term T)
    (fun j hj => hv j (by simpa using (List.mem_filter.1 hj).2))] at hc
  rw [hc] at hc'
  cases hc'
  rw [← e, ← e']

/-- The keys of `deriveKeys` with the answers of a cache have the zero seed at each term that the
operator does not hold and the zero pair key at itself. -/
theorem derivedShaped_cached {i : C.Party} (view : C.Party → Parts C)
    (k : Seed × (C.Term → Seed) × (C.Party → Seed))
    (h : k ∈ simulateQ (cacheAnswer (C := C) c)
      (deriveKeys (hiddenHash (romHash C aes) D) .seedGen i view)) : DerivedShaped i k := by
  unfold deriveKeys at h
  dsimp only at h
  split_ifs at h with hp
  swap
  · exact absurd rfl hp
  rw [simulateQ_bind] at h
  obtain ⟨parameter, -, h⟩ := mem_setBind.1 h
  rw [simulateQ_bind] at h
  obtain ⟨term, hterm, h⟩ := mem_setBind.1 h
  rw [simulateQ_bind] at h
  obtain ⟨pair, hpair, h⟩ := mem_setBind.1 h
  rw [simulateQ_pure, mem_setPure] at h
  subst h
  refine ⟨fun T hT => ?_, ?_⟩
  · have mem : T ∈ C.terms := by simp [Committee.terms]
    have hm := mem_mapM_getD c _ C.terms term hterm (C.terms.idxOf T)
      (List.idxOf_lt_length_of_mem mem) zeroSeed
    rw [List.getElem_idxOf] at hm
    simp only [hT, ↓reduceIte] at hm
    exact hm
  · have hm := mem_mapM_getD c _ C.parties pair hpair i.val (by simp [Committee.parties]) zeroSeed
    rw [parties_getElem, dite_eq_left_of_eq_true (eq_self i)] at hm
    exact hm

variable (own : C.Party → Parts C) (inbox : C.Party → Mail C E)
  (k : C.Party → Seed × (C.Term → Seed) × (C.Party → Seed)) (shared : C.Party → List Seed)
  (der : ∀ x, Derived (hiddenHash (romHash C aes) D) c x (own x) (inbox x) (k x) (shared x))
  (rev : ∀ x j, j ≠ x → Msg.hashesOf (inbox x j) = revealTo .seedGen (own j) j x)

include rev in
/-- With honest reveals, each view has the parameter part of each operator. -/
theorem viewOf_parameter (x y : C.Party) :
    (viewOf x (own x) (inbox x) y).parameter = (own y).parameter := by
  by_cases e : y = x
  · subst e
    simp only [viewOf, ↓reduceIte]
  · simp only [viewOf, e, ↓reduceIte, rev x y e]
    exact readReveal_parameter (own y) x y

include rev in
/-- With honest reveals, the view of a holder has the part of each holder of the term. -/
theorem viewOf_term {x y : C.Party} {T : C.Term} (hx : x ∈ C.holders T) (hy : y ∈ C.holders T) :
    (viewOf x (own x) (inbox x) y).term T = (own y).term T := by
  by_cases e : y = x
  · subst e
    simp only [viewOf, ↓reduceIte]
  · simp only [viewOf, e, ↓reduceIte, rev x y e]
    exact readReveal_term (own y) x y (by simp [sharedTerms, Committee.terms, hx, hy])

include der rev in
/-- Two operators with honest reveals derive one parameter. -/
private theorem parameter_agree (x j : C.Party) : (k x).1 = (k j).1 :=
  parameter_eq aes D c _ _ _ _ (der x).1 (der j).1 fun y => by
    rw [viewOf_parameter own inbox rev x y, viewOf_parameter own inbox rev j y]

include der rev in
/-- Two holders of a term with honest reveals derive one seed of the term. -/
private theorem term_agree {x j : C.Party} {T : C.Term} (hx : x ∈ C.holders T) (hj : j ∈ C.holders T) :
    (k x).2.1 T = (k j).2.1 T :=
  term_eq aes D c _ _ _ _ (der x).1 (der j).1 hx hj fun y hy => by
    rw [viewOf_term own inbox rev hx hy, viewOf_term own inbox rev hj hy]

include der rev in
/-- With honest reveals, the echo of each operator to each other operator matches its own echo. -/
private theorem echo_agree (x j : C.Party) : echoOf .seedGen (k j) (shared j) x = echoOf .seedGen (k x) (shared x) j := by
  have list : (sharedTerms j x).map (k j).2.1 = (sharedTerms x j).map (k x).2.1 := by
    rw [sharedTerms_comm j x]
    refine List.map_congr_left fun T hT => ?_
    simp only [sharedTerms, Committee.terms, List.mem_filter, decide_eq_true_eq] at hT
    exact term_agree aes D c own inbox k shared der rev hT.2.2 hT.2.1
  obtain ⟨v, hv, ev⟩ := shared_cached aes D c (k j) (shared j) (der j).2 x
  obtain ⟨v', hv', ev'⟩ := shared_cached aes D c (k x) (shared x) (der x).2 j
  rw [list, hv'] at hv
  obtain rfl := Option.some.inj hv
  simp only [echoOf, ↓reduceIte, parameter_agree aes D c own inbox k shared der rev j x, ← ev, ev']

include der rev in
/-- With honest reveals, the keys `keysOf (k x)` of all operators agree. -/
private theorem seedsDiffer_eq_false :
    seedsDiffer D (fun x => some (keysOf (k x))) = false := by
  unfold seedsDiffer
  refine decide_eq_false ?_
  rintro ⟨i, j, ki, kj, -, -, hki, hkj, hdiff⟩
  obtain rfl := Option.some.inj hki
  obtain rfl := Option.some.inj hkj
  rcases hdiff with hpar | ⟨T, hTi, hTj, hseed⟩ | ⟨hij, hpair⟩
  · exact hpar (by simp only [keysOf, parameter_agree aes D c own inbox k shared der rev i j])
  · exact hseed (term_agree aes D c own inbox k shared der rev hTi hTj)
  · obtain ⟨v, hv, ev⟩ := pair_cached aes D c _ (k i) (der i).1 j (Ne.symm hij)
    obtain ⟨v', hv', ev'⟩ := pair_cached aes D c _ (k j) (der j).1 i hij
    rw [pairInput_eq (own i) (own j) (inbox i) (inbox j) (Ne.symm hij) (rev i j (Ne.symm hij))
      (rev j i hij), hv'] at hv
    obtain rfl := Option.some.inj hv
    exact hpair (ev.symm.trans ev')

include der in
/-- The keys `keysOf (k x)` have the shape of `deriveKeys`. -/
private theorem keysShaped_of_derived : KeysShaped D (fun x => some (keysOf (k x))) := by
  intro i ki _ hki
  obtain rfl := Option.some.inj hki
  exact derivedShaped_cached aes D c _ _ (der i).1

end Agree

section Rounds

attribute [local instance] Set.monad

variable (aes : Aes) (c : HashSpec.QueryCache)

/-- An inbox with no message or a list from each operator does not abort. -/
private theorem not_aborts_of {inbox : Mail C E}
    (h : ∀ j, inbox j = none ∨ ∃ l, inbox j = some (.hashes l)) : ¬ Aborts inbox := by
  intro ha
  obtain ⟨j, -, hj⟩ := List.any_eq_true.1 ha
  rcases h j with e | ⟨l, e⟩ <;> simp [e, Msg.isAbort] at hj

/-- With no coalition, each operator reads the messages of the other operators as they send them. -/
private theorem roundInbox_noCoalition {α : Type} (sent : C.Party → C.Party → Option (Msg E))
    (steps : C.Party → Step (StreamWorld HashSpec C) C E RealSpec α) (x : C.Party) :
    roundInbox noCoalition sent steps x = fun j => (steps j).delivered x := by
  funext j
  simp [roundInbox, noCoalition]

/-- A message of a wait step with the outbox of operator `j` that sends one list to each other
operator is no message or a list. -/
private theorem outbox_cases (x j : C.Party) (l : List Seed) :
    (if x = j then none else some (Msg.hashes (E := E) l)) = none ∨
      ∃ l', (if x = j then none else some (Msg.hashes (E := E) l)) = some (.hashes l') := by
  by_cases e : x = j
  · left
    simp [e]
  · right
    exact ⟨l, by simp [e]⟩

/-- **The honest rounds of the seed generation** with no coalition and the answers of a cache, for
first steps of the seed generation with parts that satisfy `Q`. Each operator derives its keys from
the honest reveals of the others, and keeps them. -/
theorem executePhase_seedGen_liveOf (Q : C.Party → Parts C → Prop)
    (parties : C.Party → PartyM (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C))
    (first : ∀ x step, step ∈ simulateQ (cacheAnswer c) (advance (parties x).run) →
      ∃ own cs, LiveCommit aes noCoalition c x own cs step ∧ Q x own)
    (A : NetAdversary (StreamWorld HashSpec C) C E)
    (state : A.State) (out : A.State × (C.Party → Option (Tsig.Keys C)))
    (h : out ∈ executePhase (publicRoles.through (cacheAnswer c)) noCoalition A setupRounds state
      parties) :
    ∃ (own : C.Party → Parts C) (inbox : C.Party → Mail C E)
      (k : C.Party → Seed × (C.Term → Seed) × (C.Party → Seed)) (shared : C.Party → List Seed),
      (∀ x, Q x (own x)) ∧
      (∀ x, Derived (hiddenHash (romHash C aes) noCoalition) c x (own x) (inbox x) (k x)
        (shared x)) ∧
      (∀ x j, j ≠ x → Msg.hashesOf (inbox x j) = revealTo .seedGen (own j) j x) ∧
      ∀ x, out.2 x = some (keysOf (k x)) := by
  rcases isEmpty_or_nonempty C.Party with hp | ⟨⟨j₀⟩⟩
  · exact ⟨fun x => (IsEmpty.false x).elim, fun x => (IsEmpty.false x).elim,
      fun x => (IsEmpty.false x).elim, fun x => (IsEmpty.false x).elim,
      fun x => (IsEmpty.false x).elim, fun x => (IsEmpty.false x).elim,
      fun x => (IsEmpty.false x).elim, fun x => (IsEmpty.false x).elim⟩
  have hD : ∀ x : C.Party, x ∉ (noCoalition : Coalition C).1 := fun x => by simp [noCoalition]
  unfold executePhase startSteps at h
  obtain ⟨s0, hs0, h⟩ := mem_setBind.1 h
  have h0 : ∀ x, ∃ own cs, LiveCommit aes noCoalition c x own cs (s0 x) ∧ Q x own := fun x => by
    have hm := mem_sequenceFin_set _ s0 hs0 x
    simp only [hD x, ↓reduceIte] at hm
    exact first x _ hm
  choose own cs h0 hQ using h0
  rcases mem_executeRounds_succ c noCoalition A 2 state s0 out h with ⟨hd, -⟩ | ⟨y1, hy1, h⟩
  · obtain ⟨-, resume, he, -⟩ := h0 j₀
    have hj := hd j₀ (hD j₀)
    rw [he] at hj
    simp [Step.isDone] at hj
  have h1 := mem_stepRound c noCoalition A state s0 y1 hy1
  have r1 : ∀ x, LiveReveal aes noCoalition c x (own x) (fun j => (s0 j).delivered x)
      (y1.2.1 x) := fun x => by
    obtain ⟨-, resume, he, hnext⟩ := h0 x
    have hx := h1 x (hD x)
    rw [roundInbox_noCoalition, he] at hx
    refine hnext _ _ hx (not_aborts_of fun j => ?_)
    obtain ⟨-, resume', he', -⟩ := h0 j
    rw [he', delivered_wait]
    exact outbox_cases _ _ _
  rcases mem_executeRounds_succ c noCoalition A 1 y1.1 y1.2.1 out h with ⟨hd, -⟩ | ⟨y2, hy2, h⟩
  · obtain ⟨resume, he, -⟩ := r1 j₀
    have hj := hd j₀ (hD j₀)
    rw [he] at hj
    simp [Step.isDone] at hj
  have h2 := mem_stepRound c noCoalition A y1.1 y1.2.1 y2 hy2
  have rev : ∀ x j, j ≠ x →
      Msg.hashesOf ((y1.2.1 j).delivered x) = revealTo .seedGen (own j) j x := fun x j hjx => by
    obtain ⟨resume, he, -⟩ := r1 j
    rw [he, delivered_wait]
    simp [Ne.symm hjx, Msg.hashesOf]
  have r2 : ∀ x, ∃ k shared, Derived (hiddenHash (romHash C aes) noCoalition) c x (own x)
      (fun j => (y1.2.1 j).delivered x) k shared ∧ LiveEcho c x k shared (y2.2.1 x) := fun x => by
    obtain ⟨resume, he, hnext⟩ := r1 x
    have hx := h2 x (hD x)
    rw [roundInbox_noCoalition, he] at hx
    refine hnext _ _ hx (not_aborts_of fun j => ?_) fun j hjx => ⟨?_, fun o ho => ?_⟩
    · obtain ⟨resume', he', -⟩ := r1 j
      rw [he', delivered_wait]
      exact outbox_cases _ _ _
    · rw [rev x j hjx]
      exact length_revealTo _ _ _ _
    · rw [rev x j hjx] at ho
      obtain ⟨hcsj, resume', he', -⟩ := h0 j
      have hm := mem_mapM_getD c _ C.parties (cs j) hcsj x.val (by simp [Committee.parties])
        zeroSeed
      rw [parties_getElem] at hm
      show [o] = Msg.hashesOf ((s0 j).delivered x)
      rw [he', delivered_wait]
      simp only [Ne.symm hjx, ↓reduceIte, Msg.hashesOf]
      rw [commit_unique aes noCoalition c _ _ _ _ ho hm]
  choose k shared der r2 using r2
  rcases mem_executeRounds_succ c noCoalition A 0 y2.1 y2.2.1 out h with ⟨hd, -⟩ | ⟨y3, hy3, h⟩
  · obtain ⟨resume, he, -⟩ := r2 j₀
    have hj := hd j₀ (hD j₀)
    rw [he] at hj
    simp [Step.isDone] at hj
  have h3 := mem_stepRound c noCoalition A y2.1 y2.2.1 y3 hy3
  refine ⟨own, fun x j => (y1.2.1 j).delivered x, k, shared, hQ, der, rev, fun x => ?_⟩
  rw [mem_executeRounds_zero c noCoalition A y3.1 y3.2.1 out h]
  obtain ⟨resume, he, hnext⟩ := r2 x
  have hx := h3 x (hD x)
  rw [roundInbox_noCoalition, he] at hx
  have hdone := hnext _ _ hx (not_aborts_of fun j => ?_) fun j hjx => ?_
  · change (y3.2.1 x).output = _
    rw [hdone]
    rfl
  · obtain ⟨resume', he', -⟩ := r2 j
    rw [he', delivered_wait]
    exact outbox_cases _ _ _
  · obtain ⟨resume', he', -⟩ := r2 j
    rw [he', delivered_wait]
    simp only [Ne.symm hjx, ↓reduceIte, Msg.hashesOf]
    exact echo_agree aes noCoalition c own (fun x j => (y1.2.1 j).delivered x) k shared der rev x j

/-- **The honest rounds of the seed generation** with no coalition and the answers of a cache. Each
operator derives its keys from the honest reveals of the others, and keeps them. -/
private theorem executePhase_seedGen_live (A : NetAdversary (StreamWorld HashSpec C) C E)
    (state : A.State) (out : A.State × (C.Party → Option (Tsig.Keys C)))
    (h : out ∈ executePhase (publicRoles.through (cacheAnswer c)) noCoalition A setupRounds state
      fun x => (seedGen (hiddenHash (romHash C aes) noCoalition) x :
        PartyM (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C))) :
    ∃ (own : C.Party → Parts C) (inbox : C.Party → Mail C E)
      (k : C.Party → Seed × (C.Term → Seed) × (C.Party → Seed)) (shared : C.Party → List Seed),
      (∀ x, Derived (hiddenHash (romHash C aes) noCoalition) c x (own x) (inbox x) (k x)
        (shared x)) ∧
      (∀ x j, j ≠ x → Msg.hashesOf (inbox x j) = revealTo .seedGen (own j) j x) ∧
      ∀ x, out.2 x = some (keysOf (k x)) := by
  obtain ⟨own, inbox, k, shared, -, der, rev, hout⟩ := executePhase_seedGen_liveOf aes c
    (fun _ _ => True) _ (fun x step hs => by
      obtain ⟨own, cs, h⟩ := seedGen_liveCommit aes noCoalition c x step hs
      exact ⟨own, cs, h, trivial⟩) A state out h
  exact ⟨own, inbox, k, shared, der, rev, hout⟩

end Rounds

/-- The three rounds of the seed generation with a lifted network keep the cache of the streams. -/
private theorem executePhase_seedGen_streams (aes : Aes) (D : Coalition C) (net₀ : NetAdversary HashSpec C E)
    (A : NetAdversary (StreamWorld HashSpec C) C E) (hA : A = liftNet net₀) (state : A.State)
    (w : World HashSpec C) (z : (A.State × (C.Party → Option (Tsig.Keys C))) × World HashSpec C)
    (hz : z ∈ support ((simulateQ worldImpl (executePhase publicRoles D A setupRounds state
      fun i => (seedGen (hiddenHash (romHash C aes) D) i :
        PartyM (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C)))).run w)) :
    z.2.2 = w.2 := by
  subst hA
  rw [ThresholdLeanXmss.Dkg.simulateQ_executePhase, publicRoles_through] at hz
  have keeps := executePhase_keeps D (fun _ => False) net₀ setupRounds state
    (fun i => (seedGen (hiddenHash (romHash C aes) D) i :
      PartyM (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C)))
    (fun i _ => partyKeeps_of_reach _ (reach_seedGen (romHash C aes) D (fun _ => False) i))
  -- The statement of `executePhase_keeps` has the classical equality test of `HashInput`.
  refine QueryCache.ext fun x => (keeps w z ?_).1 x id
  convert hz

attribute [local instance] Set.monad in
/-- **The honest seed generation** in the world with the hidden streams. On each path each operator
has keys, the keys agree and have the shape of `deriveKeys`, and the cache of the streams does not
change. -/
theorem honestSeedGen (aes : Aes) : HonestSeedGen (C := C) E aes := by
  intro state w z hz
  have hc := run_cacheAnswer _ w z hz z.2.1 le_rfl
  rw [ThresholdLeanXmss.Dkg.simulateQ_executePhase] at hc
  obtain ⟨own, inbox, k, shared, der, rev, hout⟩ :=
    executePhase_seedGen_live aes z.2.1 _ state z.1 hc
  have keys : z.1.2 = fun x => some (keysOf (k x)) := funext hout
  refine ⟨fun i => by rw [hout i]; rfl, ?_, ?_, ?_⟩
  · rw [keys]
    exact seedsDiffer_eq_false aes noCoalition z.2.1 own inbox k shared der rev
  · rw [keys]
    exact keysShaped_of_derived aes noCoalition z.2.1 own inbox k shared der
  · exact executePhase_seedGen_streams aes noCoalition (honestNet : NetAdversary HashSpec C E)
      (honestNet : NetAdversary (StreamWorld HashSpec C) C E) rfl state w z hz

/-- **The honest seed generation and its vote** in the world with the hidden streams. -/
theorem honestSeedPhase (aes : Aes) : HonestSeedPhase (C := C) E aes :=
  honestSeedPhase_of_seedGen aes (honestSeedGen aes)

section Ceremony

variable [Field E] [Algebra Bit E] (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E)
  (F : MpcFamily C) (mode : ReshareMode)

/-- `MpcCompletenessHidden` with the second conjunct as its one premise. -/
theorem mpcCompletenessHidden_of_near [Fintype E] (sep : F.Separated)
    (near : HiddenSessionNearDealer aes Th K F mode) :
    MpcCompletenessHidden aes Th K F mode :=
  mpcCompletenessHidden_of (sep := sep) aes Th K F mode (honestSeedPhase aes) near

end Ceremony

end ThresholdLeanXmss.Mpc
