module

public import ThresholdLeanXmssDkg.Proofs.Mpc.HiddenKeys.KeyBadHonest

/-!
# The flag of the byte world on the honest run

The keys of the honest seed generation are linked to one injective table of values, unless two
derivation cells or two drawn values repeat.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {C : Committee} {E : Type}

/-! ## Two drawn values -/

/-- After an independent uniform seed replaces one private entry, its chance of matching a value
independent of that entry is at most the reciprocal of the seed space size. -/
theorem prEvent_set_eq_le {Ω : Type} (μ : ProbComp Ω) (g : Ω → Seed → Ω)
    (hg : (μ >>= fun ω => seedLaw >>= fun v => (pure (g ω v) : ProbComp Ω)) =ᵈ μ)
    (r y : Ω → Seed) (hr : ∀ ω v, r (g ω v) = v) (hy : ∀ ω v, y (g ω v) = y ω) :
    Pr{let ω ← μ}[r ω = y ω] ≤ (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  rw [← hg.prEvent_eq]
  refine prEvent_bind_le_of_forall_le _ _ _ fun ω => ?_
  have key : ∀ v, (r (g ω v) = y (g ω v)) = (v = y ω) := fun v => by rw [hr, hy]
  simp only [map_bind, map_pure, key]
  simpa only [prEvent_map, Function.comp_def, bind_pure_comp] using prEvent_seedLaw_eq_le (y ω)

/-- Replacing one term seed by an independent uniform seed preserves the law of the private
values. -/
theorem samplePriv_setTerm (T : C.Term) :
    (samplePriv (C := C) >>= fun priv => seedLaw >>= fun v =>
      (pure ⟨priv.commit, Function.update priv.term T v, priv.pair⟩ : ProbComp (SeedPriv C))) =ᵈ
      samplePriv (C := C) := by
  unfold samplePriv
  simp only [bind_assoc, pure_bind]
  refine EvalDistEq.bind_right _ fun c => ?_
  refine (EvalDistEq.bind_right _ fun t => EvalDistEq.bind_bind_swap _ _ _).trans ?_
  have h := (seedTable_update_evalDistEq (D := C.Term) T).bind_left fun t' =>
    samplePairKeys (C := C) >>= fun p => (pure ⟨c, t', p⟩ : ProbComp (SeedPriv C))
  simpa only [bind_assoc, pure_bind, sampleSeeds] using h

/-- Replacing one pair key by an independent uniform seed preserves the law of the private
values. -/
theorem samplePriv_setPair (p : C.Pair) :
    (samplePriv (C := C) >>= fun priv => seedLaw >>= fun v =>
      (pure ⟨priv.commit, priv.term, Function.update priv.pair p v⟩ : ProbComp (SeedPriv C))) =ᵈ
      samplePriv (C := C) := by
  unfold samplePriv
  simp only [bind_assoc, pure_bind]
  refine EvalDistEq.bind_right _ fun c => EvalDistEq.bind_right _ fun t => ?_
  have h := (seedTable_update_evalDistEq (D := C.Pair) p).bind_left fun pr =>
    (pure ⟨c, t, pr⟩ : ProbComp (SeedPriv C))
  simpa only [bind_assoc, pure_bind, samplePairKeys] using h

/-- The value of each key name in the private values of the dealer. -/
def privVal (priv : SeedPriv C) : KeyName C → Seed
  | .parameter => zeroSeed
  | .term T => priv.term T
  | .pair p => priv.pair p

/-- The names of the seeds and of the pair keys. -/
def hiddenNames : List (KeyName C) :=
  C.terms.map KeyName.term ++ (Finset.univ : Finset C.Pair).toList.map KeyName.pair

/-- The enumeration lists each term or pair name only once. -/
theorem hiddenNames_nodup : (hiddenNames (C := C)).Nodup := by
  refine List.Nodup.append ((Finset.nodup_toList _).map fun _ _ h => by injection h)
    ((Finset.nodup_toList _).map fun _ _ h => by injection h) fun x hx hy => ?_
  obtain ⟨T, -, rfl⟩ := List.mem_map.1 hx
  obtain ⟨p, -, e⟩ := List.mem_map.1 hy
  cases e

/-- Every name hidden from the coalition occurs in the enumeration. -/
theorem mem_hiddenNames_of_hidden {D : Coalition C} {n : KeyName C} (h : Hidden D n) :
    n ∈ hiddenNames (C := C) := by
  rcases n with _ | T | p
  · exact h.elim
  · exact List.mem_append_left _ (List.mem_map.2 ⟨T, by simp [Committee.terms], rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.2 ⟨p, by simp, rfl⟩)

/-- For a term or pair name, matching the private value of any distinct name costs at most the
probability of guessing a uniform seed. -/
theorem prEvent_privVal_eq_le {a b : KeyName C} (ha : a ∈ hiddenNames (C := C)) (hab : a ≠ b) :
    Pr{let priv ← samplePriv (C := C)}[privVal priv a = privVal priv b] ≤
      (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  rcases a with _ | T | p
  · simp [hiddenNames] at ha
  · refine prEvent_set_eq_le _ (fun priv v => ⟨priv.commit, Function.update priv.term T v, priv.pair⟩)
      (samplePriv_setTerm T) (fun priv => priv.term T) (fun priv => privVal priv b)
      (fun _ _ => Function.update_self _ _ _) fun priv v => ?_
    rcases b with _ | T' | p'
    · rfl
    · exact Function.update_of_ne (fun e => hab (by rw [e])) _ _
    · rfl
  · refine prEvent_set_eq_le _ (fun priv v => ⟨priv.commit, priv.term, Function.update priv.pair p v⟩)
      (samplePriv_setPair p) (fun priv => priv.pair p) (fun priv => privVal priv b)
      (fun _ _ => Function.update_self _ _ _) fun priv v => ?_
    rcases b with _ | T' | p'
    · rfl
    · rfl
    · exact Function.update_of_ne (fun e => hab (by rw [e])) _ _

/-- Summing the collision probability over pairs of names bounds the chance that any private
value repeats. -/
theorem prEvent_not_nodup_privVal_le :
    Pr{let priv ← samplePriv (C := C)}[¬ ((hiddenNames (C := C)).map (privVal priv)).Nodup] ≤
      ((hiddenNames (C := C)).length.choose 2 : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ :=
  prEvent_not_nodup_map_le samplePriv privVal _ hiddenNames hiddenNames_nodup
    fun _ ha _ _ hab => prEvent_privVal_eq_le ha hab

/-! ## Linked keys of the honest seed generation -/

/-- The keys of the honest operators of the honest run are linked to one table of values that
takes two values on two hidden names. -/
private def HonestLinked (keys : C.Party → Option (Tsig.Keys C)) : Prop :=
  ∃ val : KeyName C → Seed,
    (∀ n n', Hidden noCoalition n → Hidden noCoalition n' → val n = val n' → n = n') ∧
      KeysLinked noCoalition val keys

private theorem honestLinked_keysFrom (publicParam : PublicParam) (priv : SeedPriv C)
    (h : ((hiddenNames (C := C)).map (privVal priv)).Nodup) :
    HonestLinked (keysFrom publicParam priv.term priv.pair) := by
  refine ⟨privVal priv, fun n n' hn hn' e => List.inj_on_of_nodup_map h
    (mem_hiddenNames_of_hidden hn) (mem_hiddenNames_of_hidden hn') e, fun i k _ hk => ?_⟩
  simp only [keysFrom, Option.some.injEq] at hk
  subst hk
  refine ⟨fun T hT => ?_, fun j hj => ?_⟩
  · change i ∈ C.holders T at hT
    exact ⟨by simp [Hidden, KnownTo, noCoalition],
      by simp [contextOf, prssOf, Tsig.Dealer.keys, privVal, hT]⟩
  · change ¬ j = i at hj
    exact ⟨by simp [Hidden, noCoalition], by simp [contextOf, prssOf, Tsig.Dealer.keys, privVal, hj]⟩

private theorem prEvent_freshKeys_le :
    Pr{let keys ← freshKeys (C := C)}[¬ HonestLinked keys] ≤
      ((hiddenNames (C := C)).length.choose 2 : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  unfold freshKeys
  refine prEvent_bind_le_of_forall_le _ _ _ fun v => ?_
  refine (prEvent_bind_le_prEvent_of_support _ _
    (fun priv => ¬ ((hiddenNames (C := C)).map (privVal priv)).Nodup) _ fun priv _ hnd =>
      prEvent_eq_zero_of_forall_mem_support _ _ fun k hk => ?_).trans prEvent_not_nodup_privVal_le
  rw [support_pure, Set.mem_singleton_iff] at hk
  subst hk
  exact not_not.2 (honestLinked_keysFrom _ priv (not_not.1 hnd))

/-- The derivation cells of the terms and of the pairs repeat with probability at most the sum of
the two birthday terms. -/
private theorem prEvent_keyCells_not_nodup_le :
    Pr{let own ← allParts (C := C)}[¬ (keyEntries.map (HiddenEntry.cell own)).Nodup] ≤
      ((termCount C).choose 2 : ℝ≥0∞) * ((2 ^ 256 : ℝ≥0∞)⁻¹ * (2 ^ 256 : ℝ≥0∞)⁻¹) +
        ((C.n.choose 2).choose 2 : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  have split : ∀ own : C.Party → Parts C, keyEntries.map (HiddenEntry.cell own) =
      C.terms.map (fun T => deriveBytes .seedGen .term
        ((C.parties.filter (· ∈ C.holders T)).map fun j => (own j).term T)) ++
      (Finset.univ : Finset C.Pair).toList.map (fun p =>
        deriveBytes .seedGen .pair [(own p.1.1).pair p.1.2, (own p.1.2).pair p.1.1]) := fun own => by
    simp only [keyEntries, List.map_append, List.map_map]
    rfl
  have lenT : C.terms.length = termCount C := by
    rw [Committee.terms, Finset.length_toList, Finset.card_univ, Fintype.card_finset_len,
      Fintype.card_fin]
    rfl
  refine (prEvent_mono _ _ (fun own =>
    ¬ (C.terms.map (fun T => deriveBytes .seedGen .term
      ((C.parties.filter (· ∈ C.holders T)).map fun j => (own j).term T))).Nodup ∨
    ¬ ((Finset.univ : Finset C.Pair).toList.map (fun p =>
      deriveBytes .seedGen .pair [(own p.1.1).pair p.1.2, (own p.1.2).pair p.1.1])).Nodup)
    fun own h => by
      rw [split own] at h
      by_contra hn
      simp only [not_or, not_not] at hn
      refine h (List.Nodup.append hn.1 hn.2 fun x hx hy => ?_)
      obtain ⟨T, -, rfl⟩ := List.mem_map.1 hx
      obtain ⟨p, -, e⟩ := List.mem_map.1 hy
      exact absurd (deriveBytes_inj e).1 (by decide)).trans ?_
  refine (prEvent_or_le _ _ _).trans (add_le_add ?_ ?_)
  · refine (prEvent_not_nodup_terms_le C.terms (Finset.nodup_toList _)).trans ?_
    rw [lenT]
  · refine (prEvent_not_nodup_pairs_le _ (Finset.nodup_toList _)).trans ?_
    gcongr
    rw [Finset.length_toList, Finset.card_univ]
    exact card_pair_le

private theorem prEvent_honestSeedKeys_le (aes : Aes) (Th : HashInput → HashOutput) :
    Pr{let keys ← honestSeedKeys (C := C) E aes Th}[¬ HonestLinked keys] ≤
      Pr{let own ← allParts (C := C)}[¬ (keyEntries.map (HiddenEntry.cell own)).Nodup] +
        ((hiddenNames (C := C)).length.choose 2 : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  rw [(honestSeedKeys_evalDistEq (E := E) aes Th).prEvent_eq]
  refine prEvent_bind_le_prEvent_add_of_support _ _ _ _ fun own _ hnd => ?_
  rw [(keysAt_evalDistEq own (not_not.1 hnd) _).prEvent_eq]
  exact prEvent_freshKeys_le

/-! ## The arithmetic of the bound -/

/-- Ordered pairs consist of the diagonal and both orders of every distinct unordered pair. -/
theorem two_mul_choose_two_add (m : ℕ) : 2 * m.choose 2 + m = m * m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h := Nat.choose_succ_succ m 1
    rw [Nat.choose_one_right] at h
    rw [h]
    nlinarith [ih]

/-- The PRSS key budget bounds the number of term and pair names. -/
theorem length_hiddenNames_le : (hiddenNames (C := C)).length ≤ prssKeyCount C := by
  have lenT : C.terms.length = termCount C := by
    rw [Committee.terms, Finset.length_toList, Finset.card_univ, Fintype.card_finset_len,
      Fintype.card_fin]
    rfl
  have lenP : (Finset.univ : Finset C.Pair).toList.length ≤ C.n.choose 2 := by
    rw [Finset.length_toList, Finset.card_univ]
    exact card_pair_le
  simp only [hiddenNames, List.length_append, List.length_map, lenT, prssKeyCount]
  omega

/-- Counting pairs of PRSS keys bounds the combined birthday terms by the squared key budget
divided by the seed space size when this ratio is below one. -/
private theorem birthday_sum_le (hK : prssKeyCount C * prssKeyCount C < 2 ^ 256) :
    ((termCount C).choose 2 : ℝ≥0∞) * ((2 ^ 256 : ℝ≥0∞)⁻¹ * (2 ^ 256 : ℝ≥0∞)⁻¹) +
        ((C.n.choose 2).choose 2 : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ +
        ((hiddenNames (C := C)).length.choose 2 : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ ≤
      ((prssKeyCount C * prssKeyCount C : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  set ε : ℝ≥0∞ := (2 ^ 256 : ℝ≥0∞)⁻¹
  set T := termCount C
  set P := C.n.choose 2
  set L := (hiddenNames (C := C)).length
  set K := prssKeyCount C
  have hTK : T ≤ K := Nat.le_add_right _ _
  have hPK : P ≤ K := Nat.le_add_left _ _
  have hLK : L ≤ K := length_hiddenNames_le
  have hK' : K < 2 ^ 256 := lt_of_le_of_lt (Nat.le_mul_self K) hK
  have hTc : T.choose 2 ≤ T * 2 ^ 256 := by
    have h1 : T.choose 2 ≤ T * T := (Nat.choose_le_pow T 2).trans (by rw [sq])
    exact h1.trans (Nat.mul_le_mul_left T (le_of_lt (lt_of_le_of_lt hTK hK')))
  have hcancel : (2 ^ 256 : ℝ≥0∞) * ε = 1 :=
    ENNReal.mul_inv_cancel (pow_ne_zero _ two_ne_zero) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
  have hT : (T.choose 2 : ℝ≥0∞) * (ε * ε) ≤ (T : ℝ≥0∞) * ε := by
    calc (T.choose 2 : ℝ≥0∞) * (ε * ε) = ((T.choose 2 : ℕ) : ℝ≥0∞) * ε * ε := by rw [mul_assoc]
      _ ≤ ((T * 2 ^ 256 : ℕ) : ℝ≥0∞) * ε * ε := by gcongr
      _ = (T : ℝ≥0∞) * ε := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc (T : ℝ≥0∞), hcancel, mul_one]
  have hnat : T + P.choose 2 + L.choose 2 ≤ K * K := by
    have h1 := Nat.choose_le_choose 2 hPK
    have h2 := Nat.choose_le_choose 2 hLK
    have h3 := two_mul_choose_two_add K
    omega
  calc (T.choose 2 : ℝ≥0∞) * (ε * ε) + (P.choose 2 : ℝ≥0∞) * ε + (L.choose 2 : ℝ≥0∞) * ε
      ≤ (T : ℝ≥0∞) * ε + (P.choose 2 : ℝ≥0∞) * ε + (L.choose 2 : ℝ≥0∞) * ε := by gcongr
    _ = ((T + P.choose 2 + L.choose 2 : ℕ) : ℝ≥0∞) * ε := by push_cast; ring
    _ ≤ ((K * K : ℕ) : ℝ≥0∞) * ε := by gcongr

/-! ## The honest run -/

section Honest

variable [fieldE : Field E] [Fintype E] [DecidableEq E] [bitAlgebra : Algebra Bit E]
  (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E) (F : MpcFamily C)
  (mode : ReshareMode)

omit [Fintype E] [DecidableEq E] in
/-- The flag of the honest run is at most the probability that the keys of the seed phase are not
linked. -/
private theorem honestBad_le_seedPhase (keyed : F.KeyCellsFree) (tree : F.Request) (test : SessionOutputs F → Bool) :
    Pr{let z ← (simulateQ (byteKeyImpl aes)
        (test <$> honestSession F (hiddenHash (romHash C aes) noCoalition) K mode
          tree)).run (KeyState.init (baseCache Th))}[z.2.bad = true] ≤
      Pr{let z ← (simulateQ (byteKeyImpl aes)
        (seedPhase (hiddenHash (romHash C aes) noCoalition) noCoalition
          (honestNet : NetAdversary (StreamWorld HashSpec C) C E))).run
          (KeyState.init (baseCache Th))}[¬ HonestLinked z.1.2.1] := by
  have hseed := seedPhase_reach (C := C) (E := E) aes (fun _ => False) (fun _ => zeroSeed) noCoalition
    honestNet (reach_pure trivial) (honestNet_reach _)
  simp only [honestSession, map_bind]
  refine bad_le_of_linked aes _ _ (fun _ => zeroSeed) (fun x => HonestLinked x.2.1) hseed
    (fun x hx => ?_) _ (keyState_init_linked Th _ _)
  obtain ⟨val, hinj, hlink⟩ := hx
  refine ⟨Hidden noCoalition, val, hinj, ?_⟩
  rcases x with ⟨state, keys, ok⟩
  dsimp only
  refine reach_bind _ _ (sessionRequest_linked aes noCoalition val K F keyed mode 1 honestNet
    (honestNet_reach _) (committed ok keys) (fun i k hi hk => ?_) tree _) fun r _ => ?_
  · unfold committed at hk
    split_ifs at hk
    exact hlink i k hi hk
  · rcases r with ⟨kept, _⟩
    exact reach_pure trivial

variable {F} in
omit [Fintype E] [DecidableEq E] in
/-- The keys of the seed phase in the byte world have the law of `honestSeedKeys` on each event. -/
private theorem seedPhase_byte_le_honestSeedKeys
    {C : Committee} {E : Type} [Field E] [Algebra Bit E] (aes : Aes)
    (Th : HashSig.HashInput → HashSig.HashOutput) :
    Pr{let z ← (simulateQ (byteKeyImpl aes)
        (seedPhase (hiddenHash (romHash C aes) noCoalition) noCoalition
          (honestNet : NetAdversary (StreamWorld HashSpec C) C E))).run
          (KeyState.init (baseCache Th))}[¬ HonestLinked z.1.2.1] ≤
      Pr{let keys ← honestSeedKeys (C := C) E aes Th}[¬ HonestLinked keys] := by
  have hseed := seedPhase_reach (C := C) (E := E) aes (fun _ => False) (fun _ => zeroSeed) noCoalition
    honestNet (reach_pure trivial) (honestNet_reach _)
  rw [prEvent_byteKeyImpl_eq_law aes _ (reach_mono (keyQuery_noStream _) (fun _ h => h) _ hseed) _
    fun z => ¬ HonestLinked z.2.1]
  change Pr{let z ← law (seedPhase (hiddenHash (romHash C aes) noCoalition) noCoalition
    (honestNet : NetAdversary (StreamWorld HashSpec C) C E)) ((baseCache Th, ∅) : World HashSpec C)}[
      ¬ HonestLinked z.2.1] ≤ _
  unfold seedPhase
  simp only [honestNet, pure_bind]
  rw [law_bind']
  refine (prEvent_bind_le_prEvent_of_support _ _ (fun p => ¬ HonestLinked p.1.2) _ fun p _ hp =>
    prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => ?_).trans (le_of_eq ?_)
  · rcases p with ⟨⟨state, keys⟩, w⟩
    dsimp only at hz hp ⊢
    rw [law_bind'] at hz
    simp only [law_pure, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
    obtain ⟨r, -, rfl⟩ := hz
    exact hp
  · unfold honestSeedKeys law
    rw [StateT.run'_eq, prEvent_map, prEvent_map]
    rfl

omit [Fintype E] [DecidableEq E] in
/-- The honest run has no adversary hash queries. Its byte-world flag probability is at most
`prssRandHashError C 0`. -/
theorem honestKeyBadBounded (keyed : F.KeyCellsFree) : HonestKeyBadBounded aes Th K F mode := by
  intro tree test
  set B : ℝ≥0∞ := ((termCount C).choose 2 : ℝ≥0∞) * ((2 ^ 256 : ℝ≥0∞)⁻¹ * (2 ^ 256 : ℝ≥0∞)⁻¹) +
    ((C.n.choose 2).choose 2 : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ +
    ((hiddenNames (C := C)).length.choose 2 : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹
  have total := (honestBad_le_seedPhase aes Th K F mode keyed tree test).trans
    ((seedPhase_byte_le_honestSeedKeys aes Th).trans ((prEvent_honestSeedKeys_le aes Th).trans
      (add_le_add_left prEvent_keyCells_not_nodup_le _)))
  unfold prssRandHashError
  rw [Nat.zero_add]
  by_cases hK : prssKeyCount C * prssKeyCount C < 2 ^ 256
  · refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.inv_ne_top.2 (pow_ne_zero _ two_ne_zero))) (total.trans (birthday_sum_le hK))).trans
      (le_of_eq ?_)
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_pow,
      ENNReal.toReal_ofNat, div_eq_mul_inv]
  · have one : (1 : ℝ) ≤ ((prssKeyCount C * prssKeyCount C : ℕ) : ℝ) / 2 ^ 256 := by
      rw [le_div_iff₀ (by positivity), one_mul]
      exact_mod_cast not_lt.1 hK
    refine le_trans ?_ one
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prEvent_le_one _)

end Honest

end ThresholdLeanXmss.Mpc
