module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.SeedPhaseIdealFresh

/-!
# A mismatch of the echoes is rare

The mismatch run reads the term values only after the last call of the network adversary.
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

attribute [local instance] Classical.propDecidable Set.monad

variable {C : Committee} {E : Type} (aes : Aes) (Th : HashInput → HashOutput)

/-- A uniform term seed matches a fixed seed with probability at most the reciprocal of the
seed space. -/
private theorem prEvent_sampleSeeds_eq_le (T : C.Term) (y : Seed) :
    Pr{let t ← sampleSeeds (C := C)}[t T = y] ≤ (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  have h := (seedTable_update_evalDistEq (D := C.Term) T).prEvent_eq fun t => t T = y
  unfold sampleSeeds
  rw [← h]
  refine prEvent_bind_le_of_forall_le _ _ _ fun f => ?_
  have e : (seedLaw >>= fun x => (pure (Function.update f T x) : ProbComp (C.Term → Seed))) =
      (fun x => Function.update f T x) <$> seedLaw := by
    rw [map_eq_bind_pure_comp]
    rfl
  rw [e, prEvent_map]
  simpa only [Function.comp_def, Function.update_self] using prEvent_seedLaw_eq_le y

/-- **Hidden-list cell**. Two operators hash their shared keys at this input using `t` for each
hidden shared term. -/
private def HidCell (D : Coalition C) (t : C.Term → Seed) (q : HashInput) : Prop :=
  ∃ k j : C.Party, HiddenList D k j ∧ ∃ g : C.Term → Seed,
    (∀ T ∈ sharedTerms k j, ¬ KnownTo D.1 T → g T = t T) ∧
      q = sharedKeysBytes .seedGen ((sharedTerms k j).map g)

private theorem hidCell_sharedKeysCell {D : Coalition C} {t : C.Term → Seed} {q : HashInput}
    (h : HidCell D t q) : SharedKeysCell q := by
  obtain ⟨_, _, _, g, _, rfl⟩ := h
  exact ⟨_, rfl⟩

/-- The union bound charges one guess of a uniform term seed for each ordered pair of
operators. -/
private theorem prEvent_hidCell_le (D : Coalition C) (q : HashInput) :
    Pr{let t ← sampleSeeds (C := C)}[HidCell D t q] ≤ ((C.n * C.n : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  have card : Fintype.card (C.Party × C.Party) = C.n * C.n := by
    simp [Fintype.card_prod, Committee.n]
  have e : ∀ t, HidCell D t q ↔ ∃ p : C.Party × C.Party, HiddenList D p.1 p.2 ∧
      ∃ g : C.Term → Seed, (∀ T ∈ sharedTerms p.1 p.2, ¬ KnownTo D.1 T → g T = t T) ∧
        q = sharedKeysBytes .seedGen ((sharedTerms p.1 p.2).map g) := fun t =>
    ⟨fun ⟨k, j, h⟩ => ⟨(k, j), h⟩, fun ⟨p, h⟩ => ⟨p.1, p.2, h⟩⟩
  simp only [e]
  rw [← card]
  refine prEvent_exists_le_card_mul _ _ fun p => ?_
  by_cases hp : HiddenList D p.1 p.2
  · obtain ⟨T, hT, hTk⟩ := hp
    let y : Seed := if h : ∃ g : C.Term → Seed, q = sharedKeysBytes .seedGen ((sharedTerms p.1 p.2).map g)
      then h.choose T else zeroSeed
    refine (prEvent_mono _ _ _ fun t ht => ?_).trans (prEvent_sampleSeeds_eq_le T y)
    obtain ⟨-, g, hg, hq⟩ := ht
    have hex : ∃ g : C.Term → Seed, q = sharedKeysBytes .seedGen ((sharedTerms p.1 p.2).map g) := ⟨g, hq⟩
    have hy : y = hex.choose T := by simp only [y, hex, ↓reduceDIte]
    have hL := (sharedKeysBytes_inj (hq.symm.trans hex.choose_spec)).2
    rw [hy, ← (List.map_eq_map_iff.1 hL) T hT, hg T hT hTk]
  · exact (prEvent_eq_zero_of_forall_not _ _ fun t ht => hp ht.1).le.trans zero_le

section Priv

variable {ι : Type} {hs : OracleSpec ι} (hash : Hash C (OracleComp (unifSpec + hs))) (D : Coalition C)
  (priv priv' : SeedPriv C)

private theorem commitSteps_outbox_priv (own : C.Party → Parts C) (cs : C.Party → List Seed) (i c : C.Party) :
    (commitSteps (E := E) hash D priv own cs i).outbox c = (commitSteps hash D priv' own cs i).outbox c := by
  unfold commitSteps
  split_ifs <;> rfl

private theorem roundInbox_commitSteps_priv (own : C.Party → Parts C) (cs : C.Party → List Seed)
    (sent : C.Party → C.Party → Option (Msg E)) :
    roundInbox D sent (commitSteps hash D priv own cs) = roundInbox D sent (commitSteps hash D priv' own cs) := by
  funext j k
  unfold roundInbox commitSteps
  split_ifs <;> rfl

private theorem revealSteps_outbox_priv (own : C.Party → Parts C) (ib : C.Party → Mail C E) (i c : C.Party) :
    (revealSteps hash D priv own ib i).outbox c = (revealSteps hash D priv' own ib i).outbox c := by
  unfold revealSteps
  split_ifs <;> rfl

private theorem roundInbox_revealSteps_priv (own : C.Party → Parts C) (ib : C.Party → Mail C E)
    (sent : C.Party → C.Party → Option (Msg E)) :
    roundInbox D sent (revealSteps hash D priv own ib) = roundInbox D sent (revealSteps hash D priv' own ib) := by
  funext j k
  unfold roundInbox revealSteps
  split_ifs <;> rfl

end Priv

/-- The commit and reveal inboxes before honest operators process the reveals, or `none` on
early termination. This computation does not read the term values. -/
private def echoPre (D : Coalition C) (net : NetAdversary HashSpec C E) (own : C.Party → Parts C)
    (c : C.Party → C.Party → Seed) :
    OracleComp (unifSpec + StreamWorld HashSpec C) (Option ((C.Party → Mail C E) × (C.Party → Mail C E))) :=
  (liftNet net).start >>= fun s =>
    OverPermutation.sequenceFin (fun i => if i ∈ D.1 then pure [] else
      idealCommitments (hiddenHash (romHash C aes) D) D ⟨c, fun _ => zeroSeed, fun _ => zeroSeed⟩ i
        (own i)) >>= fun cs =>
    if ∀ i, i ∉ D.1 → i ∈ D.1 then pure none else
      (liftNet net).round s (fun c' i => if c' ∈ D.1 ∧ i ∉ D.1 then
        (commitSteps (hiddenHash (romHash C aes) D) D ⟨c, fun _ => zeroSeed, fun _ => zeroSeed⟩ own cs
          i).outbox c' else none) >>= fun x =>
      if ∀ i, i ∉ D.1 → i ∈ D.1 ∨ Aborts (roundInbox D x.2 (commitSteps (hiddenHash (romHash C aes) D)
          D ⟨c, fun _ => zeroSeed, fun _ => zeroSeed⟩ own cs) i) then pure none else
        (liftNet net).round x.1 (fun c' i => if c' ∈ D.1 ∧ i ∉ D.1 then
          (revealSteps (hiddenHash (romHash C aes) D) D ⟨c, fun _ => zeroSeed, fun _ => zeroSeed⟩ own
            (roundInbox D x.2 (commitSteps (hiddenHash (romHash C aes) D) D
              ⟨c, fun _ => zeroSeed, fun _ => zeroSeed⟩ own cs)) i).outbox c' else none) >>= fun y =>
        pure (some (roundInbox D x.2 (commitSteps (hiddenHash (romHash C aes) D) D
            ⟨c, fun _ => zeroSeed, fun _ => zeroSeed⟩ own cs),
          roundInbox D y.2 (revealSteps (hiddenHash (romHash C aes) D) D
            ⟨c, fun _ => zeroSeed, fun _ => zeroSeed⟩ own (roundInbox D x.2 (commitSteps
              (hiddenHash (romHash C aes) D) D ⟨c, fun _ => zeroSeed, fun _ => zeroSeed⟩ own cs)))))

/-- Honest operators process the reveals with term values `t` after the last adversary call.
The result records `EchoMismatch`. -/
private def echoSuf (D : Coalition C) (own : C.Party → Parts C) (c : C.Party → C.Party → Seed)
    (t : C.Term → Seed) :
    Option ((C.Party → Mail C E) × (C.Party → Mail C E)) → OracleComp (unifSpec + StreamWorld HashSpec C) Bool
  | none => pure false
  | some (ib, rev) => OverPermutation.sequenceFin (revealResult (hiddenHash (romHash C aes) D) D
      ⟨c, t, fun _ => zeroSeed⟩ own ib rev) >>= fun ys => pure (decide (EchoMismatch D ys))

/-- The mismatch run is its part before the honest computations of the reveal round and then
these computations. -/
private theorem echoBadRun_eq (D : Coalition C) (net : NetAdversary HashSpec C E) (own : C.Party → Parts C)
    (c : C.Party → C.Party → Seed) (t : C.Term → Seed) :
    echoBadRun aes D net own c t = echoPre aes D net own c >>= echoSuf (E := E) aes D own c t := by
  unfold echoBadRun echoPre commitMismatch revealMismatch
  simp only [commitSteps_outbox_priv (hiddenHash (romHash C aes) D) D ⟨c, t, fun _ => zeroSeed⟩
      ⟨c, fun _ => zeroSeed, fun _ => zeroSeed⟩,
    roundInbox_commitSteps_priv (hiddenHash (romHash C aes) D) D ⟨c, t, fun _ => zeroSeed⟩
      ⟨c, fun _ => zeroSeed, fun _ => zeroSeed⟩,
    revealSteps_outbox_priv (hiddenHash (romHash C aes) D) D ⟨c, t, fun _ => zeroSeed⟩
      ⟨c, fun _ => zeroSeed, fun _ => zeroSeed⟩,
    roundInbox_revealSteps_priv (hiddenHash (romHash C aes) D) D ⟨c, t, fun _ => zeroSeed⟩
      ⟨c, fun _ => zeroSeed, fun _ => zeroSeed⟩, bind_assoc]
  refine bind_congr fun s => ?_
  refine bind_congr fun cs => ?_
  split_ifs with h1
  · simp only [pure_bind, echoSuf]
  · simp only [bind_assoc]
    refine bind_congr fun x => ?_
    split_ifs with h2
    · simp only [pure_bind, echoSuf]
    · simp only [bind_assoc, pure_bind, echoSuf]

section Cache

variable (D : Coalition C) (c : HashSpec.QueryCache)

/-- A kept reveal result reads its keys and its shared keys with the answers of the cache. -/
private theorem mem_revealResult {priv : SeedPriv C} {own : C.Party → Parts C} {ib rev : C.Party → Mail C E}
    {j : C.Party} {y : (Seed × (C.Term → Seed) × (C.Party → Seed)) × List Seed}
    (h : some y ∈ simulateQ (cacheAnswer (C := C) c)
      (revealResult (hiddenHash (romHash C aes) D) D priv own ib rev j)) :
    y.1 ∈ simulateQ (cacheAnswer (C := C) c)
        (deriveKeysIdeal (hiddenHash (romHash C aes) D) D priv j (viewOf j (own j) (rev j))) ∧
      y.2 ∈ simulateQ (cacheAnswer (C := C) c) (C.parties.mapM fun k =>
        (hiddenHash (romHash C aes) D).sharedKeys .seedGen ((sharedTerms j k).map y.1.2.1)) := by
  unfold revealResult at h
  split_ifs at h with h1 h2
  · rw [simulateQ_pure, mem_setPure] at h
    exact absurd h (by simp)
  · rw [simulateQ_pure, mem_setPure] at h
    exact absurd h (by simp)
  · rw [simulateQ_bind] at h
    obtain ⟨opens, -, h⟩ := mem_setBind.1 h
    split_ifs at h with hc
    · rw [simulateQ_bind] at h
      obtain ⟨keys, hk, h⟩ := mem_setBind.1 h
      rw [simulateQ_bind] at h
      obtain ⟨shared, hs, h⟩ := mem_setBind.1 h
      rw [simulateQ_pure, mem_setPure] at h
      obtain rfl := Option.some.inj h
      exact ⟨hk, hs⟩
    · rw [simulateQ_pure, mem_setPure] at h
      exact absurd h (by simp)

/-- The derived keys hold the private value at each hidden term that the operator holds. -/
private theorem deriveKeysIdeal_term {priv : SeedPriv C} {i : C.Party} {view : C.Party → Parts C}
    {k : Seed × (C.Term → Seed) × (C.Party → Seed)}
    (h : k ∈ simulateQ (cacheAnswer (C := C) c)
      (deriveKeysIdeal (hiddenHash (romHash C aes) D) D priv i view))
    (T : C.Term) (hT : i ∈ C.holders T) (hk : ¬ KnownTo D.1 T) : k.2.1 T = priv.term T := by
  unfold deriveKeysIdeal at h
  rw [simulateQ_bind] at h
  obtain ⟨parameter, -, h⟩ := mem_setBind.1 h
  rw [simulateQ_bind] at h
  obtain ⟨term, hterm, h⟩ := mem_setBind.1 h
  rw [simulateQ_bind] at h
  obtain ⟨pair, -, h⟩ := mem_setBind.1 h
  rw [simulateQ_pure, mem_setPure] at h
  subst h
  have hmem : T ∈ C.terms := by simp [Committee.terms]
  have hm := mem_mapM_getD c _ C.terms term hterm (C.terms.idxOf T)
    (List.idxOf_lt_length_iff.2 hmem) zeroSeed
  rw [List.getElem_idxOf] at hm
  simp only [hT, hk, ↓reduceIte] at hm
  rw [simulateQ_pure, mem_setPure] at hm
  exact hm

private theorem holder_of_mem_sharedTerms {i j : C.Party} {T : C.Term} (h : T ∈ sharedTerms i j) :
    i ∈ C.holders T := by
  simp only [sharedTerms, List.mem_filter, decide_eq_true_eq] at h
  exact h.2.1

/-- After the honest computations of the reveal round with a mismatch of the echoes, the last
cache has two cells of the hidden lists with one answer. -/
private theorem echoSuf_collision (own : C.Party → Parts C) (cv : C.Party → C.Party → Seed) (t : C.Term → Seed)
    (ib rev : C.Party → Mail C E) (w : World HashSpec C) (z : Bool × World HashSpec C)
    (hz : z ∈ support ((simulateQ worldImpl (echoSuf aes D own cv t (some (ib, rev)))).run w))
    (h : z.1 = true) : CacheHasCollision (regionCache (HidCell D t) z.2.1) := by
  have hmem := run_cacheAnswer _ w z hz z.2.1 le_rfl
  simp only [echoSuf] at hmem
  rw [simulateQ_bind, ThresholdLeanXmss.Dkg.simulateQ_sequenceFin] at hmem
  obtain ⟨ys, hys, hb⟩ := mem_setBind.1 hmem
  rw [simulateQ_pure, mem_setPure, h] at hb
  have hm : EchoMismatch D ys := of_decide_eq_true hb.symm
  have hy := mem_sequenceFin_set _ ys hys
  obtain ⟨j, k, yj, yk, -, -, -, hyj, hyk, hh, hne⟩ := hm
  have rk := hy k
  have rj := hy j
  rw [hyk] at rk
  rw [hyj] at rj
  obtain ⟨dk, sk⟩ := mem_revealResult aes D z.2.1 rk
  obtain ⟨dj, sj⟩ := mem_revealResult aes D z.2.1 rj
  obtain ⟨v, hv, ev⟩ := shared_cached aes D z.2.1 yk.1 yk.2 sk j
  obtain ⟨v', hv', ev'⟩ := shared_cached aes D z.2.1 yj.1 yj.2 sj k
  have tk : ∀ T ∈ sharedTerms k j, ¬ KnownTo D.1 T → yk.1.2.1 T = t T := fun T hT hK =>
    deriveKeysIdeal_term aes D z.2.1 dk T (holder_of_mem_sharedTerms hT) hK
  have tj : ∀ T ∈ sharedTerms j k, ¬ KnownTo D.1 T → yj.1.2.1 T = t T := fun T hT hK =>
    deriveKeysIdeal_term aes D z.2.1 dj T (holder_of_mem_sharedTerms hT) hK
  have hh' : HiddenList D j k := (hiddenList_comm D k j).1 hh
  have key : (sharedTerms k j).map (pubSeeds D yk.1) = (sharedTerms j k).map (pubSeeds D yj.1) ↔
      (sharedTerms k j).map yk.1.2.1 = (sharedTerms j k).map yj.1.2.1 := by
    rw [sharedTerms_comm j k, List.map_eq_map_iff, List.map_eq_map_iff]
    refine forall₂_congr fun T hT => ?_
    unfold pubSeeds
    by_cases hK : KnownTo D.1 T
    · simp only [hK, ↓reduceIte]
    · simp only [hK, ↓reduceIte, true_iff]
      rw [tk T hT hK, tj T (sharedTerms_comm k j ▸ hT) hK]
  unfold echoInputOf at hne
  simp only [hh, hh', ↓reduceIte, echoOf, List.cons_append, List.nil_append, List.cons.injEq,
    and_true, key] at hne
  by_cases hL : (sharedTerms k j).map yk.1.2.1 = (sharedTerms j k).map yj.1.2.1
  · rw [hL, hv'] at hv
    obtain rfl := Option.some.inj hv
    have hX : yk.2.getD j.val zeroSeed = yj.2.getD k.val zeroSeed := ev.symm.trans ev'
    exact absurd (by simp only [hX, hL]) hne
  · have hA : yk.2.getD j.val zeroSeed = yj.2.getD k.val zeroSeed := by
      by_contra hX
      exact hne (by simp only [hX, hL, and_false])
    have same : v = v' := read_digestEquiv_injective (ev.trans (hA.trans ev'.symm))
    have ck : HidCell D t (sharedKeysBytes .seedGen ((sharedTerms k j).map yk.1.2.1)) :=
      ⟨k, j, hh, yk.1.2.1, tk, rfl⟩
    have cj : HidCell D t (sharedKeysBytes .seedGen ((sharedTerms j k).map yj.1.2.1)) :=
      ⟨j, k, hh', yj.1.2.1, tj, rfl⟩
    refine ⟨sharedKeysBytes .seedGen ((sharedTerms k j).map yk.1.2.1),
      sharedKeysBytes .seedGen ((sharedTerms j k).map yj.1.2.1), v, v',
      fun e => hL (sharedKeysBytes_inj e).2, ?_, ?_, heq_of_eq same⟩
    · simp only [regionCache, QueryCache.ofFn_apply, ck, ↓reduceIte, hv]
    · simp only [regionCache, QueryCache.ofFn_apply, cj, ↓reduceIte, hv']

end Cache

section Count

variable (D : Coalition C)

/-- Computations in order, each with at most `m` counted calls, make at most `N * m` counted
calls. -/
theorem isQueryBoundP_sequenceFin_le {κ α : Type} {spec : OracleSpec κ} {p : κ → Prop} {m : ℕ} :
    ∀ {N : ℕ} (X : Fin N → OracleComp spec α), (∀ i, IsQueryBoundP (X i) p m) →
      IsQueryBoundP (OverPermutation.sequenceFin X) p (N * m)
  | 0, X, _ => by simp [OverPermutation.sequenceFin]
  | N + 1, X, h => by
    simp only [OverPermutation.sequenceFin]
    refine (isQueryBoundP_bind (h 0) fun _ _ => isQueryBoundP_bind (m := 0)
      (isQueryBoundP_sequenceFin_le (fun i : Fin N => X i.succ) fun i => h i.succ) fun _ _ =>
        isQueryBoundP_pure _ _ 0).mono ?_
    rw [Nat.succ_mul]
    omega

private theorem idealCommitments_shared_bound (priv : SeedPriv C) (i : C.Party) (own : Parts C) :
    IsQueryBoundP (idealCommitments (hiddenHash (romHash C aes) D) D priv i own)
      (WorldCounted (hs := HashSpec) (C := C) SharedKeysCell) 0 :=
  isQueryBoundP_mapM_zero _ (fun j => by
    split_ifs <;> first | exact isQueryBoundP_pure _ _ _ | exact commit_bound aes D _ _ _ _) _

private theorem idealOpens_shared_bound (priv : SeedPriv C) (i : C.Party) (revealed : Mail C E) :
    IsQueryBoundP (idealOpens (hiddenHash (romHash C aes) D) D priv i revealed)
      (WorldCounted (hs := HashSpec) (C := C) SharedKeysCell) 0 :=
  isQueryBoundP_mapM_zero _ (fun j => by
    split_ifs <;> first | exact isQueryBoundP_pure _ _ _ | exact commit_bound aes D _ _ _ _) _

private theorem deriveKeysIdeal_shared_bound (priv : SeedPriv C) (i : C.Party) (view : C.Party → Parts C) :
    IsQueryBoundP (deriveKeysIdeal (hiddenHash (romHash C aes) D) D priv i view)
      (WorldCounted (hs := HashSpec) (C := C) SharedKeysCell) 0 := by
  unfold deriveKeysIdeal
  refine isQueryBoundP_bind_zero _ _ (derive_bound aes D _ _ _) fun _ => ?_
  refine isQueryBoundP_bind_zero _ _ (isQueryBoundP_mapM_zero _ (fun T => ?_) _) fun _ => ?_
  · split_ifs
    · exact derive_bound aes D _ _ _
    · exact isQueryBoundP_pure _ _ _
    · exact isQueryBoundP_pure _ _ _
  refine isQueryBoundP_bind_zero _ _ (isQueryBoundP_mapM_zero _ (fun j => ?_) _) fun _ =>
    isQueryBoundP_pure _ _ _
  split_ifs
  · exact isQueryBoundP_pure _ _ _
  · exact derive_bound aes D _ _ _
  · exact isQueryBoundP_pure _ _ _

/-- The honest computations of the reveal round of one operator call the cells of the shared keys
at most `n` times. -/
private theorem revealResult_shared_bound (priv : SeedPriv C) (own : C.Party → Parts C)
    (ib rev : C.Party → Mail C E) (j : C.Party) :
    IsQueryBoundP (revealResult (hiddenHash (romHash C aes) D) D priv own ib rev j)
      (WorldCounted (hs := HashSpec) (C := C) SharedKeysCell) C.n := by
  unfold revealResult
  split_ifs
  · exact isQueryBoundP_pure _ _ _
  · exact isQueryBoundP_pure _ _ _
  refine (isQueryBoundP_bind (n := 0) (m := C.n) (idealOpens_shared_bound aes D _ _ _)
    fun opens _ => ?_).mono (by omega)
  split_ifs
  · refine (isQueryBoundP_bind (n := 0) (m := C.n) (deriveKeysIdeal_shared_bound aes D _ _ _)
      fun keys _ => ?_).mono (by omega)
    have shared := isQueryBoundP_mapM_one _ (fun k => sharedKeys_bound (C := C) aes D .seedGen
      ((sharedTerms j k).map keys.2.1)) C.parties
    rw [show C.parties.length = C.n by simp [Committee.parties]] at shared
    exact (isQueryBoundP_bind (n := C.n) (m := 0) shared fun _ _ => isQueryBoundP_pure _ _ _).mono
      (by omega)
  · exact isQueryBoundP_pure _ _ _

/-- The honest computations of the reveal round call the cells of the hidden lists at most `n * n`
times. -/
private theorem echoSuf_bound (own : C.Party → Parts C) (cv : C.Party → C.Party → Seed) (t : C.Term → Seed)
    (r : Option ((C.Party → Mail C E) × (C.Party → Mail C E))) :
    IsQueryBoundP (echoSuf aes D own cv t r) (WorldCounted (hs := HashSpec) (C := C) (HidCell D t))
      (C.n * C.n) := by
  have imp : ∀ x, WorldCounted (hs := HashSpec) (C := C) (HidCell D t) x →
      WorldCounted (hs := HashSpec) (C := C) SharedKeysCell x := by
    rintro ((_ | _) | _ | _) h
    all_goals first | exact absurd h id | exact hidCell_sharedKeysCell h
  rcases r with _ | ⟨ib, rev⟩
  · exact isQueryBoundP_pure _ _ _
  refine OracleComp.IsQueryBoundP.of_imp imp ?_
  have seq := isQueryBoundP_sequenceFin_le _ fun j =>
    revealResult_shared_bound aes D ⟨cv, t, fun _ => zeroSeed⟩ own ib rev j
  simp only [echoSuf]
  exact (isQueryBoundP_bind (m := 0) seq fun _ _ => isQueryBoundP_pure _ _ _).mono (by omega)

/-- The prefix counts the adversary's calls at startup and in the commit and reveal rounds. -/
private theorem echoPre_bound (net : NetAdversary HashSpec C E) (start step : ℕ)
    (hstart : IsQueryBoundP net.start (IsNetHash HashSpec) start)
    (hstep : ∀ state sent, IsQueryBoundP (net.round state sent) (IsNetHash HashSpec) step)
    (own : C.Party → Parts C) (cv : C.Party → C.Party → Seed) :
    IsQueryBoundP (echoPre aes D net own cv) (WorldCounted (hs := HashSpec) (C := C) SharedKeysCell)
      (start + 2 * step) := by
  have counted : ∀ t, HashCounted SharedKeysCell t → IsNetHash HashSpec t := by
    rintro (_ | _) h
    · exact absurd h id
    · trivial
  have hr : ∀ state sent, IsQueryBoundP ((liftNet net).round state sent)
      (WorldCounted (hs := HashSpec) (C := C) SharedKeysCell) step := fun state sent =>
    liftStreams_bound ((hstep state sent).of_imp counted)
  unfold echoPre
  refine isQueryBoundP_bind (liftStreams_bound (hstart.of_imp counted)) fun s _ => ?_
  refine (isQueryBoundP_bind (n := 0) (isQueryBoundP_sequenceFin_zero _ fun i => ?_)
    fun cs _ => ?_).mono (le_of_eq (Nat.zero_add _))
  · split_ifs
    · exact isQueryBoundP_pure _ _ _
    · exact idealCommitments_shared_bound aes D _ _ _
  split_ifs
  · exact isQueryBoundP_pure _ _ _
  refine (isQueryBoundP_bind (hr _ _) fun x _ => ?_).mono (show step + step ≤ 2 * step by omega)
  split_ifs
  · exact isQueryBoundP_pure _ _ _
  exact (isQueryBoundP_bind (hr _ _) fun y _ => isQueryBoundP_pure _ _ 0).mono (le_of_eq (Nat.add_zero _))

end Count

/-- A computation accepts at most as often as its first draw gives `H`, plus a bound on the
acceptance after each draw with no `H`. -/
private theorem prEvent_bind_le_add {α : Type} (mx : ProbComp α) (f : α → ProbComp Bool) (H : α → Prop)
    {ε : ℝ≥0∞} (h : ∀ a, ¬ H a → Pr{let b ← f a}[b = true] ≤ ε) :
    Pr{let b ← mx >>= f}[b = true] ≤ Pr{let a ← mx}[H a] + ε := by
  rw [OracleComp.prEvent_bind_eq_tsum, OracleComp.prEvent_eq_tsum_ite mx H]
  have one : ∑' a, Pr{let z ← mx}[z = a] ≤ 1 := by
    have e := OracleComp.prEvent_eq_tsum_ite mx fun _ => True
    simp only [ite_true] at e
    rw [← e]
    exact prEvent_le_one _
  calc ∑' a, Pr{let z ← mx}[z = a] * Pr{let b ← f a}[b = true]
      ≤ ∑' a, ((if H a then Pr{let z ← mx}[z = a] else 0) + Pr{let z ← mx}[z = a] * ε) := by
        refine tsum_le_tsum fun a => ?_
        by_cases ha : H a
        · simp only [ha, ↓reduceIte]
          exact le_add_right (mul_le_of_le_one_right' (prEvent_le_one _))
        · simp only [ha, ↓reduceIte, zero_add]
          gcongr
          exact h a ha
    _ = (∑' a, if H a then Pr{let z ← mx}[z = a] else 0) + (∑' a, Pr{let z ← mx}[z = a]) * ε := by
        rw [tsum_add, ENNReal.tsum_mul_right]
    _ ≤ _ := add_le_add le_rfl (mul_le_of_le_one_left' one)

/-- `prEvent_bind_le_add` with a secret draw and then a computation. -/
private theorem prEvent_bind_bind_le_add {σ β : Type} (secret : ProbComp σ) (R : ProbComp β)
    (f : σ → β → ProbComp Bool) (H : σ → β → Prop) {ε : ℝ≥0∞}
    (h : ∀ s p, ¬ H s p → Pr{let b ← f s p}[b = true] ≤ ε) :
    Pr{let b ← secret >>= fun s => R >>= fun p => f s p}[b = true] ≤
      Pr{let s ← secret; let p ← R}[H s p] + ε := by
  have e : (secret >>= fun s => R >>= fun p => f s p) =
      (secret >>= fun s => R >>= fun p => pure (s, p)) >>= fun x => f x.1 x.2 := by
    simp only [bind_assoc, pure_bind]
  have e' : Pr{let s ← secret; let p ← R}[H s p] =
      Pr{let x ← secret >>= fun s => R >>= fun p => pure (s, p)}[H x.1 x.2] := by
    simp only [prEvent_norm]
  rw [e, e']
  exact prEvent_bind_le_add _ _ _ fun x hx => h x.1 x.2 hx

/-- For fixed parts and commitments, a mismatch costs a guess in the prefix or a collision
among honest shared-key queries. -/
private theorem echoBadRun_le (D : Coalition C) (net : NetAdversary HashSpec C E) (start step : ℕ)
    (hstart : IsQueryBoundP net.start (IsNetHash HashSpec) start)
    (hstep : ∀ state sent, IsQueryBoundP (net.round state sent) (IsNetHash HashSpec) step)
    (own : C.Party → Parts C) (cv : C.Party → C.Party → Seed) :
    Pr{let b ← sampleSeeds (C := C) >>= fun t =>
        law (echoBadRun aes D net own cv t) (baseCache Th, ∅)}[b = true] ≤
      ((start + 2 * step : ℕ) : ℝ≥0∞) * (((C.n * C.n : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹) +
        birthdaySum 0 (C.n * C.n) := by
  simp only [echoBadRun_eq, law_bind']
  have key := prEvent_bind_bind_le_add (sampleSeeds (C := C))
    ((simulateQ worldImpl (echoPre aes D net own cv)).run (baseCache Th, ∅))
    (fun t p => law (echoSuf aes D own cv t p.1) p.2)
    (fun t p => ∃ q, HidCell D t q ∧ p.2.1 q ≠ none) (ε := birthdaySum 0 (C.n * C.n))
  refine (key fun t p hp => ?_).trans (add_le_add ?_ le_rfl)
  · obtain ⟨r, w⟩ := p
    have empty : ∀ q, HidCell D t q → w.1 q = none := fun q hq => by
      by_contra h
      exact hp ⟨q, hq, h⟩
    rcases r with _ | ⟨ib, rev⟩
    · simp only [echoSuf, law_pure]
      simp
    have adds := adds_simulateQ_worldImpl
      (fun q hq => sharedKeysCell_card q (hidCell_sharedKeysCell hq)) _ _
      (echoSuf_bound aes D own cv t (some (ib, rev)))
    have birthday := collision_le_of_adds adds w empty
    dsimp only
    unfold law
    rw [StateT.run'_eq, prEvent_map]
    exact (prEvent_mono_of_support _ _ _ fun z hz hb =>
      echoSuf_collision aes D own cv t ib rev w z hz hb).trans birthday
  · have guess := prEvent_newCell_guess_le_of_first (Pd := SharedKeysCell)
      (echoPre aes D net own cv) (start + 2 * step) (echoPre_bound aes D net start step hstart hstep own cv)
      (baseCache Th, ∅) (sampleSeeds (C := C)) (HidCell D) (fun _ _ h => hidCell_sharedKeysCell h) _
      (prEvent_hidCell_le D)
    refine le_trans (prEvent_bind_map_mono _ _ _ _ fun t p h => ?_) guess
    obtain ⟨q, hq, hne⟩ := h
    obtain ⟨keys, rfl⟩ := hidCell_sharedKeysCell hq
    exact ⟨_, hq, baseCache_setupBytes (C := C) Th (.sharedKeys .seedGen keys), hne⟩

/-- **A mismatch of the echoes is rare.** -/
theorem seedPhaseEchoBad : SeedPhaseEchoBad C E aes Th := by
  intro D net start step hstart hstep
  have bound : Pr{let b ← (simulateQ worldImpl (drawIdeal fun own c t (_ : C.Pair → Seed) =>
      echoBadRun aes D net own c t)).run' (baseCache Th, ∅)}[b = true] ≤
      ((start + 2 * step : ℕ) : ℝ≥0∞) * (((C.n * C.n : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹) +
        birthdaySum 0 (C.n * C.n) := by
    unfold drawIdeal
    simp only [run'_coins_bind]
    refine prEvent_bind_le_of_forall_le _ _ _ fun own => ?_
    refine prEvent_bind_le_of_forall_le _ _ _ fun c => ?_
    rw [((EvalDistEq.bind_bind_swap (sampleSeeds (C := C)) (samplePairKeys (C := C))
      fun t _ => (simulateQ worldImpl (echoBadRun aes D net own c t)).run' (baseCache Th, ∅)).prEvent_eq
        fun b => b = true)]
    refine prEvent_bind_le_of_forall_le _ _ _ fun _ => ?_
    exact echoBadRun_le aes Th D net start step hstart hstep own c
  have hhit : ((start + 2 * step : ℕ) : ℝ≥0∞) * (((C.n * C.n : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.inv_ne_top.2 (pow_ne_zero _ two_ne_zero)))
  have hbs : birthdaySum 0 (C.n * C.n) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (birthdaySum_zero_le_ofReal _)
  rw [streamAccepts_eq_world]
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hhit, hbs⟩) bound).trans ?_
  rw [ENNReal.toReal_add hhit hbs]
  unfold echoInputError
  refine add_le_add ?_ (birthdaySum_zero_le _)
  have count : (start + 2 * step) * (C.n * C.n) ≤
      C.n * C.n * (start + (setupRounds + 1) * step + C.n * C.n) := by
    rw [show setupRounds = 3 from rfl]
    nlinarith [Nat.zero_le (C.n * C.n), Nat.zero_le step]
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, ENNReal.toReal_ofNat, div_eq_mul_inv, ← mul_assoc,
    ← Nat.cast_mul]
  gcongr

/-- **The ideal seed phase holds fresh hidden values**, with the bound on the calls of the network
adversary. -/
theorem seedPhaseIdealResamplesCounted : SeedPhaseIdealResamplesCounted C E aes Th :=
  seedPhaseIdealResamplesCounted_of_echo aes Th (seedPhaseEchoHides_of_input aes Th
    (seedPhaseEchoInput_of_mid aes Th (seedPhaseEchoMid_of_bad aes Th (seedPhaseEchoBad aes Th))))

end ThresholdLeanXmss.Dkg.SeedGeneration
