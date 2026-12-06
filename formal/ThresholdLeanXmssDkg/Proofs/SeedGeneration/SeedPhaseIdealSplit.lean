module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.SeedPhaseIdealRounds

/-!
# The drawn hidden cells as fresh private values

The ideal seed phase reads only the hidden entries of its private values.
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

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}

/-- **Agreement on hidden entries** requires equal commitments between honest operators, equal
seeds for terms the coalition lacks and equal keys for pairs of honest operators. -/
def PrivAgree (D : Coalition C) (priv priv' : SeedPriv C) : Prop :=
  (∀ i j, i ∉ D.1 → j ∉ D.1 → priv.commit i j = priv'.commit i j) ∧
    (∀ T, ¬ KnownTo D.1 T → priv.term T = priv'.term T) ∧
    ∀ p : C.Pair, p.1.1 ∉ D.1 → p.1.2 ∉ D.1 → priv.pair p = priv'.pair p

section Priv

variable (hash : Hash C (OracleComp (unifSpec + hs))) {D : Coalition C} {priv priv' : SeedPriv C}
  (h : PrivAgree D priv priv') {i : C.Party} (hi : i ∉ D.1)

include h hi

private theorem idealCommitments_privAgree (own : Parts C) :
    idealCommitments hash D priv i own = idealCommitments hash D priv' i own := by
  unfold idealCommitments
  congr 1
  funext j
  by_cases hj : j ∈ D.1
  · simp only [hj, not_true_eq_false, ↓reduceIte]
  · simp only [hj, not_false_eq_true, ↓reduceIte, h.1 i j hi hj]

private theorem idealOpens_privAgree (revealed : Mail C E) :
    idealOpens hash D priv i revealed = idealOpens hash D priv' i revealed := by
  unfold idealOpens
  congr 1
  funext j
  split_ifs with hj
  · rw [h.1 j i hj.1 hi]
  · rfl

private theorem deriveKeysIdeal_privAgree (view : C.Party → Parts C) :
    deriveKeysIdeal hash D priv i view = deriveKeysIdeal hash D priv' i view := by
  unfold deriveKeysIdeal
  have terms : (C.terms.mapM fun T => if i ∈ C.holders T then
      (if KnownTo D.1 T then hash.derive .seedGen .term
        ((C.parties.filter (· ∈ C.holders T)).map fun j => (view j).term T) else pure (priv.term T))
      else pure zeroSeed) = (C.terms.mapM fun T => if i ∈ C.holders T then
      (if KnownTo D.1 T then hash.derive .seedGen .term
        ((C.parties.filter (· ∈ C.holders T)).map fun j => (view j).term T) else pure (priv'.term T))
      else pure zeroSeed) := by
    congr 1
    funext T
    split_ifs with hT hK
    · rfl
    · rw [h.2.1 T hK]
    · rfl
  have pairs : (C.parties.mapM fun j => if hji : j = i then pure zeroSeed else
      (if j ∈ D.1 then hash.derive .seedGen .pair
        [(view (C.pairOf i j (Ne.symm hji)).1.1).pair (C.pairOf i j (Ne.symm hji)).1.2,
          (view (C.pairOf i j (Ne.symm hji)).1.2).pair (C.pairOf i j (Ne.symm hji)).1.1]
      else pure (priv.pair (C.pairOf i j (Ne.symm hji))))) =
      (C.parties.mapM fun j => if hji : j = i then pure zeroSeed else
      (if j ∈ D.1 then hash.derive .seedGen .pair
        [(view (C.pairOf i j (Ne.symm hji)).1.1).pair (C.pairOf i j (Ne.symm hji)).1.2,
          (view (C.pairOf i j (Ne.symm hji)).1.2).pair (C.pairOf i j (Ne.symm hji)).1.1]
      else pure (priv'.pair (C.pairOf i j (Ne.symm hji))))) := by
    congr 1
    funext j
    split_ifs with hji hj
    · rfl
    · rfl
    · have honest : (C.pairOf i j (Ne.symm hji)).1.1 ∉ D.1 ∧
          (C.pairOf i j (Ne.symm hji)).1.2 ∉ D.1 := by
        rcases pairOf_cases i j (Ne.symm hji) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          rw [h1, h2] <;> exact ⟨by assumption, by assumption⟩
      rw [h.2.2 _ honest.1 honest.2]
  rw [terms, pairs]

private theorem seedGenIdeal_privAgree (own : Parts C) :
    (seedGenIdeal hash D priv i own : PartyM hs C E RealSpec _) = seedGenIdeal hash D priv' i own := by
  unfold seedGenIdeal idealCommit idealReveal
  simp only [idealCommitments_privAgree hash h hi, idealOpens_privAgree hash h hi,
    deriveKeysIdeal_privAgree hash h hi]

end Priv

/-- **The ideal seed phase reads only the hidden entries** of its private values. -/
private theorem seedPhaseIdealWith_privAgree (hash : Hash C (OracleComp (unifSpec + hs))) {D : Coalition C}
    {priv priv' : SeedPriv C} (h : PrivAgree D priv priv') (A : NetAdversary hs C E)
    (own : C.Party → Parts C) :
    seedPhaseIdealWith hash D priv A own = seedPhaseIdealWith hash D priv' A own := by
  unfold seedPhaseIdealWith
  refine bind_congr fun state => ?_
  rw [executePhase_congr_honest publicRoles D A setupRounds state _ _ fun i hi =>
    seedGenIdeal_privAgree hash h hi (own i)]

/-- Probabilities lie in the unit interval, so their absolute difference is at most one. -/
theorem abs_toReal_prEvent_sub_le_one {α β : Type} (mx : ProbComp α) (my : ProbComp β)
    (p : α → Prop) (q : β → Prop) :
    |(Pr{let x ← mx}[p x]).toReal - (Pr{let y ← my}[q y]).toReal| ≤ 1 := by
  have hx : (Pr{let x ← mx}[p x]).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by rw [ENNReal.ofReal_one]; exact prEvent_le_one _)
  have hy : (Pr{let y ← my}[q y]).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by rw [ENNReal.ofReal_one]; exact prEvent_le_one _)
  rw [abs_le]
  constructor <;> linarith [ENNReal.toReal_nonneg (a := Pr{let x ← mx}[p x]),
    ENNReal.toReal_nonneg (a := Pr{let y ← my}[q y])]

/-- A pointwise bound for the good draws gives a bound of the two binds by the probability of a
bad draw and the third continuation. -/
theorem abs_prEvent_bind_sub_le_split {X : Type} (μ : ProbComp X) (k0 k1 kh : X → ProbComp Bool)
    (Good : X → Prop)
    (h : ∀ x, Good x → |(Pr{let b ← k0 x}[b = true]).toReal - (Pr{let b ← k1 x}[b = true]).toReal| ≤
      (Pr{let b ← kh x}[b = true]).toReal) :
    |(Pr{let b ← μ >>= k0}[b = true]).toReal - (Pr{let b ← μ >>= k1}[b = true]).toReal| ≤
      (Pr{let x ← μ}[¬ Good x]).toReal + (Pr{let b ← μ >>= kh}[b = true]).toReal := by
  let kh' : X → ProbComp Bool := fun x => if Good x then kh x else pure true
  have h' : ∀ x, |(Pr{let b ← k0 x}[b = true]).toReal - (Pr{let b ← k1 x}[b = true]).toReal| ≤
      (Pr{let b ← kh' x}[b = true]).toReal := fun x => by
    by_cases hx : Good x
    · simpa only [kh', hx, ↓reduceIte] using h x hx
    · simp only [kh', hx, ↓reduceIte]
      simpa using abs_toReal_prEvent_sub_le_one (k0 x) (k1 x) (· = true) (· = true)
  have split : Pr{let b ← μ >>= kh'}[b = true] ≤
      Pr{let x ← μ >>= pure}[¬ Good x] + Pr{let b ← μ >>= kh}[b = true] :=
    prEvent_bind_le_add_of_forall_le μ kh' pure kh (· = true) (¬ Good ·) (· = true) fun x => by
      by_cases hx : Good x
      · simp only [kh', hx, ↓reduceIte]
        exact le_add_self
      · simp [kh', hx]
  rw [bind_pure] at split
  calc _ ≤ (Pr{let b ← μ >>= kh'}[b = true]).toReal := abs_prEvent_bind_sub_le μ k0 k1 kh' h'
    _ ≤ (Pr{let x ← μ}[¬ Good x] + Pr{let b ← μ >>= kh}[b = true]).toReal :=
      ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨prEvent_ne_top _, prEvent_ne_top _⟩) split
    _ = _ := ENNReal.toReal_add (prEvent_ne_top _) (prEvent_ne_top _)

section Ideal

variable {E : Type} (aes : Aes) (Th : HashInput → HashOutput)

/-- The run of the ideal seed phase with a rest from the start cache, with the private values
`priv`. -/
def idealRun (D : Coalition C) (net : NetAdversary HashSpec C E)
    (rest : net.State × (C.Party → Option (Tsig.Keys C)) × Bool →
      OracleComp (unifSpec + StreamWorld HashSpec C) Bool)
    (priv : SeedPriv C) (own : C.Party → Parts C) : ProbComp (Bool × World HashSpec C) :=
  (simulateQ worldImpl (Prod.fst <$> seedPhaseIdealWith (hiddenHash (romHash C aes) D) D priv
    (liftNet net) own >>= rest)).run (baseCache Th, ∅)

/-- Agreement on the hidden private entries suffices for equal ideal runs with the same
continuation. -/
theorem idealRun_privAgree (D : Coalition C) (net : NetAdversary HashSpec C E)
    (rest : net.State × (C.Party → Option (Tsig.Keys C)) × Bool →
      OracleComp (unifSpec + StreamWorld HashSpec C) Bool)
    {priv priv' : SeedPriv C} (h : PrivAgree D priv priv') (own : C.Party → Parts C) :
    idealRun aes Th D net rest priv own = idealRun aes Th D net rest priv' own := by
  unfold idealRun
  rw [seedPhaseIdealWith_privAgree _ h]

/-- The ideal seed phase with a rest accepts as the draw of the parts and of the private values
followed by `idealRun`. -/
theorem streamAccepts_seedPhaseIdeal (D : Coalition C) (net : NetAdversary HashSpec C E)
    (rest : net.State × (C.Party → Option (Tsig.Keys C)) × Bool →
      OracleComp (unifSpec + StreamWorld HashSpec C) Bool) :
    streamAccepts (baseCache Th) (seedPhaseIdeal aes D net >>= rest) =
      (Pr{let b ← allParts >>= fun own => samplePriv >>= fun priv =>
        Prod.fst <$> idealRun aes Th D net rest priv own}[b = true]).toReal := by
  rw [streamAccepts_eq_world]
  unfold seedPhaseIdeal idealRun
  rw [bind_assoc, simulateQ_bind, StateT.run'_eq, StateT.run_bind, run_liftComp_coins,
    bind_map_left, map_bind]
  refine congrArg (fun m : ProbComp Bool => (Pr{let b ← m}[b = true]).toReal) (bind_congr fun own => ?_)
  rw [bind_assoc, simulateQ_bind, StateT.run_bind, run_liftComp_coins, bind_map_left, map_bind]
  rfl

variable (C) in
/-- **Hidden-cell collision allowance** for each comparison of the real and ideal seed phases. -/
def hiddenCellsError : ℝ := (((C.n * C.n + seedHideCells C) ^ 2 : ℕ) : ℝ) / 2 ^ 258

variable (C) in
/-- **Drawn hidden cells are fresh private values**. If the hidden cells of `own` are pairwise
different, the private values read from their draws have the law of `samplePriv` for each
computation that reads only the hidden entries. -/
def PresampledPrivLaw : Prop :=
  ∀ (D : Coalition C) (own : C.Party → Parts C), (idealHiddenCells D own).Nodup →
    ∀ (s0 : HashSpec.QueryCache) {β : Type} (g : SeedPriv C → ProbComp β),
      (∀ priv priv', PrivAgree D priv priv' → g priv = g priv') →
      (presampleCells (idealHiddenCells D own).dedup s0 >>= fun s =>
        g (cachedPriv own fun b => (s b).getD 0)) =ᵈ (samplePriv >>= g)

variable (C) in
/-- **The hidden cells are pairwise different**, except with probability `hiddenCellsError`. -/
def IdealHiddenCellsDistinct : Prop :=
  ∀ D : Coalition C,
    (Pr{let own ← allParts (C := C)}[¬ (idealHiddenCells D own).Nodup]).toReal ≤ hiddenCellsError C

variable (C) (E) in
/-- **Hidden-cell guess bound**. Each counted call can guess a hidden input. The bound also
charges `hiddenCellsError` for honest calls. -/
def SeedPhaseIdealHit : Prop :=
  ∀ (D : Coalition C) (net : NetAdversary HashSpec C E) (start step tail : ℕ),
    IsQueryBoundP net.start (IsNetHash HashSpec) start →
    (∀ state sent, IsQueryBoundP (net.round state sent) (IsNetHash HashSpec) step) →
    ∀ rest : net.State × (C.Party → Option (Tsig.Keys C)) × Bool →
        OracleComp (unifSpec + StreamWorld HashSpec C) Bool,
      (∀ z, IsQueryBoundP (rest z) (WorldCounted (hs := HashSpec) (SeedGenCell C)) tail) →
        (Pr{let b ← allParts >>= fun own => samplePriv >>= fun priv =>
            (fun z => decide (∃ y, y ∈ idealHiddenCells D own ∧ z.2.1 y ≠ none)) <$>
              idealRun aes Th D net rest priv own}[b = true]).toReal ≤
          (((start + (setupRounds + 1) * step + tail) * (C.n * C.n + seedHideCells C) : ℕ) : ℝ) /
            2 ^ 256 + hiddenCellsError C

/-- The law of the sampled private values, the query guess bound and the probability of a
repeated hidden cell bound the change to the ideal phase with the parts drawn first. -/
theorem seedPhaseIdealRestEager_of_split (law : PresampledPrivLaw C)
    (hit : SeedPhaseIdealHit C E aes Th) (distinct : IdealHiddenCellsDistinct C) :
    SeedPhaseIdealRestEager C E aes Th := by
  intro D net start step tail hstart hstep rest hrest
  rw [streamAccepts_seedPhase_presampled aes (seedPhaseCachedEq_of_rounds aes
    (seedPhaseCachedRounds aes)) Th D net rest, streamAccepts_seedPhaseIdeal aes Th D net rest]
  have pointwise : ∀ own : C.Party → Parts C, (idealHiddenCells D own).Nodup →
      |(Pr{let b ← presampleCells (idealHiddenCells D own).dedup (baseCache Th) >>= fun s =>
          Prod.fst <$> (simulateQ worldImpl (Prod.fst <$> seedPhaseIdealWith
            (hiddenHash (romHash C aes) D) D (cachedPriv own fun b => (s b).getD 0) (liftNet net)
              own >>= rest)).run (s, ∅)}[b = true]).toReal -
        (Pr{let b ← samplePriv >>= fun priv =>
          Prod.fst <$> idealRun aes Th D net rest priv own}[b = true]).toReal| ≤
        (Pr{let b ← samplePriv >>= fun priv =>
          (fun z => decide (∃ y, y ∈ (idealHiddenCells D own).dedup ∧ z.2.1 y ≠ none)) <$>
            idealRun aes Th D net rest priv own}[b = true]).toReal := fun own hgood => by
    have hp := presample_abs_sub_le_hit (idealHiddenCells D own).dedup (baseCache Th)
      (fun x hx => baseCache_seedGenCell Th
        (seedGenCell_of_mem_idealHiddenCells (List.mem_dedup.1 hx))) ∅
      (fun s => Prod.fst <$> seedPhaseIdealWith (hiddenHash (romHash C aes) D) D
        (cachedPriv own fun b => (s b).getD 0) (liftNet net) own >>= rest)
    have lawA := law D own hgood (baseCache Th)
      (fun priv => Prod.fst <$> idealRun aes Th D net rest priv own)
      fun priv priv' h => by rw [idealRun_privAgree aes Th D net rest h]
    have lawB := law D own hgood (baseCache Th)
      (fun priv => (fun z => decide (∃ y, y ∈ (idealHiddenCells D own).dedup ∧ z.2.1 y ≠ none)) <$>
        idealRun aes Th D net rest priv own)
      fun priv priv' h => by rw [idealRun_privAgree aes Th D net rest h]
    rw [← lawA.prEvent_eq, ← lawB.prEvent_eq]
    exact hp
  have split := abs_prEvent_bind_sub_le_split allParts _ _ _ _ pointwise
  refine split.trans ?_
  have h1 := distinct D
  have h2 := hit D net start step tail hstart hstep rest hrest
  simp only [List.mem_dedup] at h2 ⊢
  have e : seedPhaseIdealError C (start + (setupRounds + 1) * step) tail =
      hiddenCellsError C + ((((start + (setupRounds + 1) * step + tail) *
        (C.n * C.n + seedHideCells C) : ℕ) : ℝ) / 2 ^ 256 + hiddenCellsError C) := by
    unfold seedPhaseIdealError hiddenCellsError
    rw [show (2 : ℝ) ^ 258 = 2 ^ 257 * 2 from pow_succ 2 257]
    generalize (2 : ℝ) ^ 257 = K
    generalize (2 : ℝ) ^ 256 = K'
    ring
  rw [e]
  linarith

end Ideal

end ThresholdLeanXmss.Dkg.SeedGeneration
