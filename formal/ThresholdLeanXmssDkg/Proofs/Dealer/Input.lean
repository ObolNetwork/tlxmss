module

public import ThresholdLeanXmssDkg.Proofs.Dealer.Echo

/-!
# Consistency of keys after comparing echo inputs

Each honest operator that keeps its keys receives the other honest operators' echoes as sent.
Agreement on the echoed inputs rules out inconsistent honest keys after a successful vote.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable Set.monad

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS sampleSeeds samplePairKeys

variable {C : Committee} {E : Type}

section Stages

variable (cc : HashSpec.QueryCache) (D : Coalition C)

/-- **Input echo stage**. The operator sends `inputOut` and keeps its keys only if each echo
matches. -/
private def InputEchoStage (i : C.Party) (k : Seed × (C.Term → Seed) × (C.Party → Seed)) (shared : List Seed)
    (step : Step (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C × (C.Party → Parts C))) : Prop :=
  ∃ resume, step = .wait (inputOut D i k shared) resume ∧
    ∀ inbox next out, next ∈ simulateQ (cacheAnswer cc) (advance (resume inbox)) →
      next.output = some out →
        out.1 = keysOf k ∧ ∀ j, j ≠ i → Msg.hashesOf (inbox j) = echoInputOf D i k shared j

/-- The step of operator `i` before the reveal round of `seedGenInput`. -/
private def InputRevealStage (i : C.Party)
    (step : Step (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C × (C.Party → Parts C))) : Prop :=
  ∃ outbox resume, step = .wait outbox resume ∧
    ∀ inbox next, next ∈ simulateQ (cacheAnswer cc) (advance (resume inbox)) →
      next = .done none ∨ ∃ k shared, InputEchoStage cc D i k shared next

/-- The step of operator `i` before the commit round of `seedGenInput`. -/
private def InputCommitStage (i : C.Party)
    (step : Step (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C × (C.Party → Parts C))) : Prop :=
  ∃ outbox resume, step = .wait outbox resume ∧
    ∀ inbox next, next ∈ simulateQ (cacheAnswer cc) (advance (resume inbox)) →
      next = .done none ∨ InputRevealStage cc D i next

/-- The first step of `seedGenInput` of an honest operator. -/
private theorem seedGenInput_commitStage (hash : Hash C (OracleComp (unifSpec + StreamWorld HashSpec C)))
    (priv : SeedPriv C) (i : C.Party) (own : Parts C)
    (step : Step (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C × (C.Party → Parts C)))
    (h : step ∈ simulateQ (cacheAnswer cc) (advance (seedGenInput hash D priv i own).run)) :
    InputCommitStage cc D i step := by
  unfold seedGenInput seedGenEcho inputCommit inputReveal inputEcho at h
  rw [advance_localStep_bind, simulateQ_bind] at h
  obtain ⟨commitments, -, h⟩ := mem_setBind.1 h
  rw [advance_exchange_bind, simulateQ_pure, mem_setPure] at h
  subst h
  refine ⟨_, _, rfl, fun inbox next hn => ?_⟩
  by_cases ha : (C.parties.any fun j => Msg.isAbort (inbox j)) = true
  · rw [advance_exchangeResume_abort _ _ ha, simulateQ_pure, mem_setPure] at hn
    exact Or.inl hn
  right
  rw [exchangeResume_of_not_abort _ _ ha, advance_exchange_bind, simulateQ_pure, mem_setPure] at hn
  subst hn
  refine ⟨_, _, rfl, fun inbox2 next hn => ?_⟩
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
  obtain ⟨k, -, hn⟩ := mem_setBind.1 hn
  rw [advance_localStep_bind, simulateQ_bind] at hn
  obtain ⟨shared, -, hn⟩ := mem_setBind.1 hn
  rw [advance_exchange_bind, simulateQ_pure, mem_setPure] at hn
  subst hn
  refine ⟨k, shared, _, rfl, fun inbox3 next out hn hK => ?_⟩
  by_cases ha3 : (C.parties.any fun j => Msg.isAbort (inbox3 j)) = true
  · rw [advance_exchangeResume_abort _ _ ha3, simulateQ_pure, mem_setPure] at hn
    subst hn
    cases hK
  rw [exchangeResume_of_not_abort _ _ ha3, advance_require_bind] at hn
  split_ifs at hn with hreq3
  · rw [advance_run_pure, simulateQ_pure, mem_setPure] at hn
    subst hn
    obtain rfl := Option.some.inj hK
    exact ⟨rfl, hreq3⟩
  · rw [simulateQ_pure, mem_setPure] at hn
    subst hn
    cases hK

variable {cc D}

/-- An operator that keeps keys has a commit, reveal and echo trace that identifies its keys
and the echoes it sent and received. -/
private theorem inputStage_chain (i : C.Party)
    (s0 s1 s2 s3 : Step (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C × (C.Party → Parts C)))
    (in1 in2 in3 : Mail C E) (h0 : InputCommitStage cc D i s0) (h1 : NextIn cc in1 s0 s1)
    (h2 : NextIn cc in2 s1 s2) (h3 : NextIn cc in3 s2 s3) {out : Tsig.Keys C × (C.Party → Parts C)}
    (hK : s3.output = some out) :
    ∃ k shared, s2.delivered = inputOut D i k shared ∧ out.1 = keysOf k ∧
      ∀ j, j ≠ i → Msg.hashesOf (in3 j) = echoInputOf D i k shared j := by
  obtain ⟨outbox, resume, rfl, hc⟩ := h0
  rcases hc in1 s1 h1 with rfl | ⟨outbox1, resume1, rfl, hr⟩
  · cases h2
    cases h3
    cases hK
  rcases hr in2 s2 h2 with rfl | ⟨k, shared, resume2, rfl, he⟩
  · cases h3
    cases hK
  obtain ⟨hKk, hecho⟩ := he in3 s3 out h3 hK
  exact ⟨k, shared, rfl, hKk, hecho⟩

private theorem inputStage_output_zero {i : C.Party}
    {s0 : Step (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C × (C.Party → Parts C))}
    (h0 : InputCommitStage cc D i s0) : s0.output = none := by
  obtain ⟨_, _, rfl, _⟩ := h0
  rfl

private theorem inputStage_output_one {i : C.Party}
    {s0 s1 : Step (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C × (C.Party → Parts C))}
    {in1 : Mail C E} (h0 : InputCommitStage cc D i s0) (h1 : NextIn cc in1 s0 s1) :
    s1.output = none := by
  obtain ⟨outbox, resume, rfl, hc⟩ := h0
  rcases hc in1 s1 h1 with rfl | ⟨_, _, rfl, _⟩ <;> rfl

private theorem inputStage_output_two {i : C.Party}
    {s0 s1 s2 : Step (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C × (C.Party → Parts C))}
    {in1 in2 : Mail C E} (h0 : InputCommitStage cc D i s0) (h1 : NextIn cc in1 s0 s1)
    (h2 : NextIn cc in2 s1 s2) : s2.output = none := by
  obtain ⟨outbox, resume, rfl, hc⟩ := h0
  rcases hc in1 s1 h1 with rfl | ⟨outbox1, resume1, rfl, hr⟩
  · cases h2
    rfl
  rcases hr in2 s2 h2 with rfl | ⟨k, shared, resume2, rfl, _⟩ <;> rfl

/-- Two honest operators that keep keys derive them from their own views. Each receives the
echo that the other sent. -/
private theorem executePhase_seedGenInput_pair
    (hash : Hash C (OracleComp (unifSpec + StreamWorld HashSpec C))) (priv : SeedPriv C)
    (own : C.Party → Parts C) (A : NetAdversary (StreamWorld HashSpec C) C E) (state : A.State)
    (out : A.State × (C.Party → Option (Tsig.Keys C × (C.Party → Parts C))))
    (h : out ∈ executePhase (publicRoles.through (cacheAnswer cc)) D A setupRounds state
      fun x => seedGenInput hash D priv x (own x))
    {i j : C.Party} (hi : i ∉ D.1) (hj : j ∉ D.1) (hij : i ≠ j)
    {Ki Kj : Tsig.Keys C × (C.Party → Parts C)} (hKi : out.2 i = some Ki) (hKj : out.2 j = some Kj) :
    ∃ ki kj si sj, Ki.1 = keysOf ki ∧ Kj.1 = keysOf kj ∧
      echoInputOf D j kj sj i = echoInputOf D i ki si j := by
  unfold executePhase startSteps at h
  obtain ⟨s0, hs0, h⟩ := mem_setBind.1 h
  have h0 : ∀ x, x ∉ D.1 → InputCommitStage cc D x (s0 x) := fun x hx => by
    have hm := mem_sequenceFin_set _ s0 hs0 x
    simp only [hx, ↓reduceIte] at hm
    exact seedGenInput_commitStage cc D hash priv x (own x) _ hm
  rcases mem_executeRounds_succ cc D A 2 state s0 out h with ⟨-, rfl⟩ | ⟨y1, hy1, h⟩
  · change (s0 i).output = some Ki at hKi
    rw [inputStage_output_zero (h0 i hi)] at hKi
    cases hKi
  have h1 := mem_stepRound cc D A state s0 y1 hy1
  rcases mem_executeRounds_succ cc D A 1 y1.1 y1.2.1 out h with ⟨-, rfl⟩ | ⟨y2, hy2, h⟩
  · change (y1.2.1 i).output = some Ki at hKi
    rw [inputStage_output_one (h0 i hi) (h1 i hi)] at hKi
    cases hKi
  have h2 := mem_stepRound cc D A y1.1 y1.2.1 y2 hy2
  rcases mem_executeRounds_succ cc D A 0 y2.1 y2.2.1 out h with ⟨-, rfl⟩ | ⟨y3, hy3, h⟩
  · change (y2.2.1 i).output = some Ki at hKi
    rw [inputStage_output_two (h0 i hi) (h1 i hi) (h2 i hi)] at hKi
    cases hKi
  have h3 := mem_stepRound cc D A y2.1 y2.2.1 y3 hy3
  rw [mem_executeRounds_zero cc D A y3.1 y3.2.1 out h] at hKi hKj
  change (y3.2.1 i).output = some Ki at hKi
  change (y3.2.1 j).output = some Kj at hKj
  obtain ⟨k_i, shared_i, echo_i, eq_i, recv_i⟩ :=
    inputStage_chain i _ _ _ _ _ _ _ (h0 i hi) (h1 i hi) (h2 i hi) (h3 i hi) hKi
  obtain ⟨k_j, shared_j, echo_j, eq_j, -⟩ :=
    inputStage_chain j _ _ _ _ _ _ _ (h0 j hj) (h1 j hj) (h2 j hj) (h3 j hj) hKj
  refine ⟨k_i, k_j, shared_i, shared_j, eq_i, eq_j, ?_⟩
  have e := recv_i j (Ne.symm hij)
  simp only [roundInbox, hj, ↓reduceIte] at e
  rw [← e]
  rw [echo_j]
  unfold inputOut
  simp only [hij, ↓reduceIte]
  rfl

end Stages

/-- Two honest operators share a term that no corrupt operator holds. -/
private theorem hiddenList_of_honest {D : Coalition C} {i j : C.Party} (hi : i ∉ D.1) (hj : j ∉ D.1)
    (hij : i ≠ j) : HiddenList D i j := by
  have hn : 2 ≤ C.n := by
    have := i.isLt
    have := j.isLt
    have := Fin.val_ne_of_ne hij
    omega
  have hU : D.1 ⊆ (Finset.univ.erase i).erase j := fun x hx =>
    Finset.mem_erase.2 ⟨fun h => hj (h ▸ hx),
      Finset.mem_erase.2 ⟨fun h => hi (h ▸ hx), Finset.mem_univ _⟩⟩
  have hcard : C.t - 1 ≤ ((Finset.univ.erase i).erase j).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hij, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    unfold Committee.n at hn ⊢
    omega
  obtain ⟨S, hDS, hSU, hS⟩ := Finset.exists_subsuperset_card_eq hU D.2 hcard
  have hjS : j ∉ S := fun h => (Finset.mem_erase.1 (hSU h)).1 rfl
  have hiS : i ∉ S := fun h => (Finset.mem_erase.1 (Finset.mem_erase.1 (hSU h)).2).1 rfl
  refine ⟨⟨S, hS⟩, ?_, ?_⟩
  · simp [sharedTerms, Committee.terms, Committee.holders, hiS, hjS]
  · rintro ⟨x, hx, hxh⟩
    simp only [Committee.holders, Finset.mem_compl] at hxh
    exact hxh (hDS hx)

/-- With the answers of a cache, the vote `true` comes only with keys at each honest operator. -/
private theorem voteResult_keys (cc : HashSpec.QueryCache) (D : Coalition C)
    (hash : Hash C (OracleComp (unifSpec + StreamWorld HashSpec C)))
    (A : NetAdversary (StreamWorld HashSpec C) C E) (p : A.State × (C.Party → Option (Tsig.Keys C)))
    (z : A.State × (C.Party → Option (Tsig.Keys C)) × Bool)
    (hz : z ∈ simulateQ (cacheAnswer cc) (voteResult hash D A p)) (hok : z.2.2 = true) :
    z.2.1 = p.2 ∧ ∀ i, i ∉ D.1 → (p.2 i).isSome := by
  unfold voteResult at hz
  rw [simulateQ_bind] at hz
  obtain ⟨q, hq, hz⟩ := mem_setBind.1 hz
  rw [simulateQ_pure, mem_setPure] at hz
  subst hz
  refine ⟨rfl, fun i hi => ?_⟩
  unfold voteRound at hq
  rw [simulateQ_bind] at hq
  obtain ⟨honest, hh, hq⟩ := mem_setBind.1 hq
  rw [simulateQ_bind] at hq
  obtain ⟨⟨st, sent⟩, -, hq⟩ := mem_setBind.1 hq
  simp only [simulateQ_pure, mem_setPure] at hq
  subst hq
  simp only [decision, decide_eq_true_eq] at hok
  obtain ⟨v, hv, hall⟩ := hok
  have hb := hall i
  simp only [broadcast, hi, ↓reduceIte, Option.some.injEq] at hb
  rw [simulateQ_sequenceFin] at hh
  have hm := mem_sequenceFin_set _ honest hh i
  cases hp : p.2 i with
  | some _ => rfl
  | none =>
    simp only [hp, Option.map_none, simulateQ_pure, mem_setPure] at hm
    exact absurd (hm.symm.trans hb) (Ne.symm hv)

/-- With the answers of a cache, no result of a seed phase of `seedGenInput` has the seed phase
event after `keysWith`. -/
private theorem phaseInput_agree_set (cc : HashSpec.QueryCache) (D : Coalition C)
    (hash : Hash C (OracleComp (unifSpec + StreamWorld HashSpec C))) (priv : SeedPriv C)
    (own : C.Party → Parts C) (A : NetAdversary (StreamWorld HashSpec C) C E) (t : C.Term → Seed)
    (pr : C.Pair → Seed) (z : A.State × (C.Party → Option (Tsig.Keys C)) × Bool)
    (hz : z ∈ simulateQ (cacheAnswer cc)
      (Prod.fst <$> phaseWith hash D A fun i => seedGenInput hash D priv i (own i))) :
    ¬ SeedPhaseBad D (keysWith D t pr z) := by
  rintro ⟨hok, hbad⟩
  rw [fst_phaseWith] at hz
  rw [simulateQ_bind] at hz
  obtain ⟨st0, -, hz⟩ := mem_setBind.1 hz
  rw [simulateQ_bind, simulateQ_map, ThresholdLeanXmss.Dkg.simulateQ_executePhase] at hz
  obtain ⟨r, hr, hz⟩ := mem_setBind.1 hz
  obtain ⟨out, hout, rfl⟩ := hr
  obtain ⟨hzk, hkeys⟩ := voteResult_keys cc D hash A _ z hz hok
  have held : ∀ i k, (keysWith D t pr z).2.1 i = some k →
      ∃ K, out.2 i = some K ∧ k = ThresholdLeanXmss.Mpc.hiddenKeys D t pr i K.1 := by
    intro i k hk
    simp only [keysWith, hzk, projOut, Option.map_map] at hk
    cases ho : out.2 i with
    | none => simp [ho] at hk
    | some K =>
      simp only [ho, Option.map_some, Option.some.injEq, Function.comp_apply] at hk
      exact ⟨K, rfl, hk.symm⟩
  rcases hbad with hdiffer | hsplit
  · simp only [seedsDiffer, decide_eq_true_eq] at hdiffer
    obtain ⟨i, j, ki, kj, hi, hj, hki, hkj, hdiff⟩ := hdiffer
    obtain ⟨Ki, hKi, rfl⟩ := held i ki hki
    obtain ⟨Kj, hKj, rfl⟩ := held j kj hkj
    by_cases hij : i = j
    · subst hij
      rw [hKi] at hKj
      obtain rfl := Option.some.inj hKj
      rcases hdiff with h | ⟨T, _, _, h⟩ | ⟨h, _⟩ <;> exact absurd rfl h
    obtain ⟨k_i, k_j, s_i, s_j, eq_i, eq_j, echo⟩ :=
      executePhase_seedGenInput_pair hash priv own A st0 out hout hi hj hij hKi hKj
    have hidden_ji := hiddenList_of_honest hj hi (Ne.symm hij)
    have hidden_ij := hiddenList_of_honest hi hj hij
    simp only [echoInputOf, hidden_ji, hidden_ij, ↓reduceIte, List.singleton_append,
      List.cons.injEq] at echo
    obtain ⟨h1, h2⟩ := echo
    rw [sharedTerms_comm j i] at h2
    rw [eq_i, eq_j] at hdiff
    rcases hdiff with hpar | ⟨T, hTi, hTj, hseed⟩ | ⟨-, hpair⟩
    · exact hpar (by simp only [ThresholdLeanXmss.Mpc.hiddenKeys, dealtKeys, keysOf, h1])
    · have hmem : T ∈ sharedTerms i j := by
        simp [sharedTerms, Committee.terms, hTi, hTj]
      have hT := (List.map_eq_map_iff.1 h2) T hmem
      apply hseed
      by_cases hk : KnownTo D.1 T
      · simp only [pubSeeds, hk, ↓reduceIte] at hT
        simp only [ThresholdLeanXmss.Mpc.hiddenKeys, dealtKeys, keysOf, hk, true_or, ↓reduceIte, hT]
      · simp only [ThresholdLeanXmss.Mpc.hiddenKeys, dealtKeys, keysOf, hk, hTi, hTj, not_true_eq_false, or_self,
          ↓reduceIte]
    · exact hpair (hiddenKeys_pairKey D t pr _ _ hi hj hij)
  · simp only [split, decide_eq_true_eq] at hsplit
    obtain ⟨-, j, -, hj, -, hnone⟩ := hsplit
    simp only [keysWith, hzk, projOut, Option.map_map, Option.isNone_iff_eq_none,
      Option.map_eq_none_iff] at hnone
    have := hkeys j hj
    simp only [projOut, Option.isSome_map] at this
    rw [hnone] at this
    exact absurd this (by simp)

/-- **No result of the seed phase with the echo on the inputs has the seed phase event.** -/
private theorem inputPhaseAgrees (aes : Aes) : InputPhaseAgrees (C := C) (E := E) aes := by
  intro D net own c t pr w z hz
  rw [StateT.run'_eq, support_map] at hz
  obtain ⟨p, hp, rfl⟩ := hz
  exact phaseInput_agree_set p.2.1 D (hiddenHash (romHash C aes) D) ⟨c, t, fun _ => zeroSeed⟩ own
    (liftNet net) t pr p.1 (run_cacheAnswer _ w p hp p.2.1 le_rfl)

section Top

variable [Field E] [Algebra Bit E]
variable (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E) (circuits : RowCircuits)
  (settings : Settings) (ceremonies : ℕ)

omit [Field E] [Algebra Bit E] in
/-- The echo error bounds the probability of a successful vote with inconsistent honest keys or
unequal delivery. -/
theorem idealSeedPhaseAgrees :
    IdealSeedPhaseAgrees (C := C) (E := E) aes Th circuits settings ceremonies :=
  idealSeedPhaseAgrees_of_input aes Th circuits settings ceremonies (inputPhaseAgrees aes)

end Top

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing
