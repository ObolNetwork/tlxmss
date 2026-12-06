module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.DealerAcceptance

/-!
# The guess bound of the ideal seed phase for each call
Replacing the real seed phase costs `hiddenCellsError` plus the hit probability, bounded
for each of the three kinds of query.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {C : Committee} {E : Type}

section Swap

variable (aes : Aes) (Th : HashInput → HashOutput)

/-- The real and the ideal seed phase with a rest differ by at most `hiddenCellsError` and the
probability that the ideal seed phase with fresh private values fills a hidden cell.
`seedPhaseIdealRest` and the first hop are two uses. -/
theorem seedPhaseIdeal_abs_le_hit (D : Coalition C) (net : NetAdversary HashSpec C E)
    (rest : net.State × (C.Party → Option (Tsig.Keys C)) × Bool →
      OracleComp (unifSpec + StreamWorld HashSpec C) Bool) :
    |streamAccepts (baseCache Th)
          (seedPhase (hiddenHash (romHash C aes) D) D (liftNet net) >>= rest) -
        streamAccepts (baseCache Th) (seedPhaseIdeal aes D net >>= rest)| ≤
      hiddenCellsError C +
        (Pr{let b ← allParts >>= fun own => samplePriv >>= fun priv =>
          (fun z => decide (∃ y, y ∈ idealHiddenCells D own ∧ z.2.1 y ≠ none)) <$>
            idealRun aes Th D net rest priv own}[b = true]).toReal := by
  rw [streamAccepts_seedPhase_eager (baseCache Th) (hiddenHash (romHash C aes) D) D (liftNet net)
    rest]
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
    have lawA := presampledPrivLaw D own hgood (baseCache Th)
      (fun priv => Prod.fst <$> idealRun aes Th D net rest priv own)
      fun priv priv' h => by rw [idealRun_privAgree aes Th D net rest h]
    have lawB := presampledPrivLaw D own hgood (baseCache Th)
      (fun priv => (fun z => decide (∃ y, y ∈ (idealHiddenCells D own).dedup ∧ z.2.1 y ≠ none)) <$>
        idealRun aes Th D net rest priv own)
      fun priv priv' h => by rw [idealRun_privAgree aes Th D net rest h]
    rw [← lawA.prEvent_eq, ← lawB.prEvent_eq]
    exact hp
  have split := abs_prEvent_bind_sub_le_split allParts _ _ _ _ pointwise
  refine split.trans ?_
  have h1 := idealHiddenCellsDistinct D
  simp only [List.mem_dedup]
  linarith

/-- The ideal seed phase with a rest fills a hidden cell with probability at most the counted
calls of each kind times the guess bound of a fixed call of that kind. -/
theorem prEvent_idealRun_hidden_le_of (D : Coalition C) (net : NetAdversary HashSpec C E)
    (start step tail : ℕ) (hstart : IsQueryBoundP net.start (IsNetHash HashSpec) start)
    (hstep : ∀ state sent, IsQueryBoundP (net.round state sent) (IsNetHash HashSpec) step)
    (rest : net.State × (C.Party → Option (Tsig.Keys C)) × Bool →
      OracleComp (unifSpec + StreamWorld HashSpec C) Bool)
    (hrest : ∀ z, IsQueryBoundP (rest z) (WorldCounted (hs := HashSpec) (SeedGenCell C)) tail)
    (εc εt εp : ℝ≥0∞)
    (hc : ∀ q a, Pr{let b ← allParts}[q ∈ hiddenCommits D (mixParts D a b)] ≤ εc)
    (ht : ∀ q a, Pr{let b ← allParts}[q ∈ hiddenTerms D (mixParts D a b)] ≤ εt)
    (hp : ∀ q a, Pr{let b ← allParts}[q ∈ hiddenPairs D (mixParts D a b)] ≤ εp) :
    Pr{let b ← allParts >>= fun own => samplePriv >>= fun priv =>
        (fun z => decide (∃ y, y ∈ idealHiddenCells D own ∧ z.2.1 y ≠ none)) <$>
          idealRun aes Th D net rest priv own}[b = true] ≤
      ((start + (setupRounds + 1) * step + tail + (C.n - D.1.card) * kindCount D .commit : ℕ) :
          ℝ≥0∞) * εc +
        ((start + (setupRounds + 1) * step + tail + (C.n - D.1.card) * kindCount D .term : ℕ) :
          ℝ≥0∞) * εt +
        ((start + (setupRounds + 1) * step + tail + (C.n - D.1.card) * kindCount D .pair : ℕ) :
          ℝ≥0∞) * εp := by
  have hc' := prEvent_idealRun_hit_le aes Th D .commit net rest (hiddenCommits D)
    (fun _ _ => kindCell_of_mem_hiddenCommits D) _ hc _
    fun priv own => idealRest_kind_bound aes D priv .commit net start step tail hstart hstep rest
      hrest own
  have ht' := prEvent_idealRun_hit_le aes Th D .term net rest (hiddenTerms D)
    (fun _ _ => kindCell_of_mem_hiddenTerms D) _ ht _
    fun priv own => idealRest_kind_bound aes D priv .term net start step tail hstart hstep rest
      hrest own
  have hp' := prEvent_idealRun_hit_le aes Th D .pair net rest (hiddenPairs D)
    (fun _ _ => kindCell_of_mem_hiddenPairs D) _ hp _
    fun priv own => idealRest_kind_bound aes D priv .pair net start step tail hstart hstep rest
      hrest own
  let Z := allParts >>= fun own => samplePriv >>= fun priv =>
    (fun z => (own, z)) <$> idealRun aes Th D net rest priv own
  have split := prEvent_mono Z (fun x => ∃ y, y ∈ idealHiddenCells D x.1 ∧ x.2.2.1 y ≠ none)
    (fun x => (∃ y ∈ hiddenCommits D x.1, x.2.2.1 y ≠ none) ∨
      ((∃ y ∈ hiddenTerms D x.1, x.2.2.1 y ≠ none) ∨ ∃ y ∈ hiddenPairs D x.1, x.2.2.1 y ≠ none))
    fun x ⟨y, hy, hz⟩ => by
      rw [idealHiddenCells_eq_append, List.mem_append, List.mem_append] at hy
      rcases hy with (hy | hy) | hy
      · exact Or.inl ⟨y, hy, hz⟩
      · exact Or.inr (Or.inl ⟨y, hy, hz⟩)
      · exact Or.inr (Or.inr ⟨y, hy, hz⟩)
  have u₁ := prEvent_or_le Z (fun x => ∃ y ∈ hiddenCommits D x.1, x.2.2.1 y ≠ none)
    (fun x => (∃ y ∈ hiddenTerms D x.1, x.2.2.1 y ≠ none) ∨
      ∃ y ∈ hiddenPairs D x.1, x.2.2.1 y ≠ none)
  have u₂ := prEvent_or_le Z (fun x => ∃ y ∈ hiddenTerms D x.1, x.2.2.1 y ≠ none)
    (fun x => ∃ y ∈ hiddenPairs D x.1, x.2.2.1 y ≠ none)
  simp only [Z, prEvent_norm] at split u₁ u₂
  simp only [prEvent_norm, decide_eq_true_eq]
  refine split.trans (u₁.trans ?_)
  rw [add_assoc]
  exact add_le_add hc' (u₂.trans (add_le_add ht' hp'))

end Swap

end ThresholdLeanXmss.Mpc

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {C : Committee}

section Targets

/-- Two commit inputs with one byte list name operators with one byte each. -/
theorem partyByte_eq_of_commitBytes_eq {i j i' j' : C.Party} {r r' : List Seed}
    (h : commitBytes .seedGen i j r = commitBytes .seedGen i' j' r') :
    partyByte i = partyByte i' ∧ partyByte j = partyByte j' := by
  unfold commitBytes at h
  obtain ⟨h1, -⟩ := List.append_inj h (by simp)
  have h2 := List.append_cancel_left h1
  simp only [List.cons.injEq, true_and, and_true] at h2
  exact h2

/-- Operator indices with the same low byte differ by a multiple of the byte alphabet size.
This bounds the number of indices for each byte. -/
private theorem card_partyByte_le (β : UInt8) :
    (Finset.univ.filter fun i : C.Party => partyByte i = β).card ≤ C.n / 256 + 1 := by
  have hinj : Set.InjOn (fun i : C.Party => i.val / 256)
      (Finset.univ.filter fun i : C.Party => partyByte i = β) := by
    intro i hi i' hi' e
    simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hi hi'
    have hm : i.val % 256 = i'.val % 256 := by
      have := congrArg UInt8.toNat (hi.trans hi'.symm)
      simpa [partyByte, UInt8.toNat_ofNat] using this
    apply Fin.ext
    rw [← Nat.div_add_mod i.val 256, ← Nat.div_add_mod i'.val 256, hm]
    simp only at e
    rw [e]
  have h := Finset.card_le_card_of_injOn (t := Finset.range (C.n / 256 + 1)) _ (fun i _ => by
    simp only [Finset.coe_range, Set.mem_Iio]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right i.2.le)) hinj
  simpa using h

variable (C) in
/-- **Commitment targets** for a fixed encoded input. Each of the two header bytes can
represent any operator with that low byte. -/
def commitTargets : ℕ := (C.n / 256 + 1) ^ 2

/-- Each byte index names a unique operator when the committee size is smaller than the byte
alphabet. -/
theorem commitTargets_eq_one (hn : C.n < 256) : commitTargets C = 1 := by
  simp [commitTargets, Nat.div_eq_of_lt hn]

/-- At most `C(n - d, 2)` pairs have two honest operators. -/
private theorem card_honestPairs_le (D : Coalition C) :
    ((Finset.univ : Finset C.Pair).filter fun p => p.1.1 ∉ D.1 ∧ p.1.2 ∉ D.1).card ≤
      (C.n - D.1.card).choose 2 := by
  have hinj : Set.InjOn (fun p : C.Pair => ({p.1.1, p.1.2} : Finset C.Party))
      ((Finset.univ : Finset C.Pair).filter fun p => p.1.1 ∉ D.1 ∧ p.1.2 ∉ D.1) := by
    rintro ⟨⟨a, b⟩, hab⟩ - ⟨⟨c, d⟩, hcd⟩ - h
    simp only at h hab hcd
    have hc : c ∈ ({a, b} : Finset C.Party) := by rw [h]; simp
    have hd : d ∈ ({a, b} : Finset C.Party) := by rw [h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
    apply Subtype.ext
    simp only [Prod.mk.injEq]
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
    · exact absurd hcd (lt_irrefl _)
    · exact ⟨rfl, rfl⟩
    · exact absurd (hab.trans hcd) (lt_irrefl _)
    · exact absurd hcd (lt_irrefl _)
  have h := Finset.card_le_card_of_injOn (t := D.1ᶜ.powersetCard 2) _ (fun p hp => by
    simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hp
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨fun x hx => ?_, Finset.card_pair (ne_of_lt p.2)⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · simpa using hp.1
    · simpa using hp.2) hinj
  rw [Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin] at h
  exact h

variable (D : Coalition C)

/-- Each header compatible with the input contributes at most one guess of a fresh seed. -/
theorem prEvent_mem_hiddenCommits_le_targets (q : HashInput) (a : C.Party → Parts C) :
    Pr{let b ← allParts}[q ∈ hiddenCommits D (mixParts D a b)] ≤
      (commitTargets C : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  let S : Finset (C.Party × C.Party) := Finset.univ.filter fun ij =>
    ij.2 ∉ D.1 ∧ ∃ r, q = commitBytes .seedGen ij.1 ij.2 r
  have hS : S.card ≤ commitTargets C := by
    by_cases hne : S.Nonempty
    · obtain ⟨ij₀, hij₀⟩ := hne
      obtain ⟨-, r₀, hr₀⟩ := (Finset.mem_filter.1 hij₀).2
      have hsub : S ⊆ (Finset.univ.filter fun i : C.Party => partyByte i = partyByte ij₀.1) ×ˢ
          (Finset.univ.filter fun j : C.Party => partyByte j = partyByte ij₀.2) := by
        intro ij hij
        obtain ⟨-, r, hr⟩ := (Finset.mem_filter.1 hij).2
        have hb := partyByte_eq_of_commitBytes_eq (hr.symm.trans hr₀)
        simp [hb.1, hb.2]
      refine (Finset.card_le_card hsub).trans ?_
      rw [Finset.card_product, commitTargets, sq]
      exact Nat.mul_le_mul (card_partyByte_le _) (card_partyByte_le _)
    · simp [Finset.not_nonempty_iff_eq_empty.1 hne]
  refine (prEvent_mono _ _ (fun b => ∃ ij ∈ S,
    q = commitBytes .seedGen ij.1 ij.2 (revealTo .seedGen (mixParts D a b ij.1) ij.1 ij.2))
    fun b hb => ?_).trans ((prEvent_exists_finset_le_card_mul (ε := (2 ^ 256 : ℝ≥0∞)⁻¹) _ _ _
      fun ij hij => ?_).trans ?_)
  · obtain ⟨i, hi, j, hj, e⟩ := by simpa only [hiddenCommits, List.mem_flatMap, List.mem_map] using hb
    have hj' : j ∉ D.1 := by simpa using (List.mem_filter.1 hj).2
    exact ⟨(i, j), Finset.mem_filter.2 ⟨Finset.mem_univ _, hj', _, e.symm⟩, e.symm⟩
  · have hj : ij.2 ∉ D.1 := (Finset.mem_filter.1 hij).2.1
    refine prEvent_allParts_unique_le (.inr ij) _ fun b v w hv hw => ?_
    have e := pair_eq_of_commitBytes_eq (hv.symm.trans hw)
    rwa [mixParts_pair D a _ _ hj, mixParts_pair D a _ _ hj,
      show ((coordSet (.inr ij) v b) ij.1).pair ij.2 = coordGet (.inr ij) (coordSet (.inr ij) v b)
        from rfl,
      show ((coordSet (.inr ij) w b) ij.1).pair ij.2 = coordGet (.inr ij) (coordSet (.inr ij) w b)
        from rfl, coordGet_coordSet_self, coordGet_coordSet_self] at e
  · gcongr

/-- For each hidden term, the fixed input specifies one independent term part for every holder. -/
theorem prEvent_mem_hiddenTerms_le_hidden (q : HashInput) (a : C.Party → Parts C) :
    Pr{let b ← allParts}[q ∈ hiddenTerms D (mixParts D a b)] ≤
      (hiddenTermCount D : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ ^ C.t := by
  let L := C.terms.filter fun T => ¬ KnownTo D.1 T
  have hlen : L.length ≤ hiddenTermCount D := by
    refine le_of_eq (congrArg List.length (List.filter_congr fun T _ => ?_))
    simp
  refine (prEvent_mono _ _ (fun b => ∃ T ∈ L.toFinset, q = deriveBytes .seedGen .term
      ((C.parties.filter (· ∈ C.holders T)).map fun j => (mixParts D a b j).term T))
    fun b hb => ?_).trans ((prEvent_exists_finset_le_card_mul
      (ε := (2 ^ 256 : ℝ≥0∞)⁻¹ ^ C.t) _ _ _ fun T hT => ?_).trans ?_)
  · obtain ⟨T, hT, e⟩ := List.mem_map.1 hb
    exact ⟨T, List.mem_toFinset.2 hT, e.symm⟩
  · have hK : ¬ KnownTo D.1 T := by
      have := (List.mem_filter.1 (List.mem_toFinset.1 hT)).2
      simpa using this
    let holdersT := C.parties.filter (· ∈ C.holders T)
    have hnd : holdersT.Nodup := List.Nodup.filter _ (List.nodup_finRange C.n)
    let cs : List (PartCoord C) := holdersT.map fun j => .inl (j, T)
    have hcs : cs.Nodup := hnd.map fun j j' e => by
      simp only [Sum.inl.injEq, Prod.mk.injEq] at e
      exact e.1
    have hcsl : cs.length = C.t := by
      rw [List.length_map]
      exact length_holderList T
    obtain ⟨v, hv⟩ : ∃ v : PartCoord C → Seed, ∀ b, q = deriveBytes .seedGen .term
        (holdersT.map fun j => (mixParts D a b j).term T) → ∀ c ∈ cs, coordGet c b = v c := by
      by_cases hex : ∃ b₀, q = deriveBytes .seedGen .term
          (holdersT.map fun j => (mixParts D a b₀ j).term T)
      · obtain ⟨b₀, h₀⟩ := hex
        refine ⟨fun c => coordGet c b₀, fun b hb c hc => ?_⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hc
        have e := (ThresholdLeanXmss.Dkg.SeedGeneration.deriveBytes_inj (hb.symm.trans h₀)).2
        have := List.map_inj_left.1 e j hj
        simpa only [coordGet, mixParts_term D a _ _ hK] using this
      · exact ⟨fun _ => zeroSeed, fun b hb => absurd ⟨b, hb⟩ hex⟩
    rw [← hcsl]
    exact (prEvent_mono _ _ _ (hv)).trans (prEvent_allParts_coords_eq_le cs hcs v)
  · gcongr
    exact_mod_cast (List.toFinset_card_le _).trans hlen

/-- For each pair of honest operators, the fixed input specifies an independent pair part from
each operator. -/
theorem prEvent_mem_hiddenPairs_le_honest (q : HashInput) (a : C.Party → Parts C) :
    Pr{let b ← allParts}[q ∈ hiddenPairs D (mixParts D a b)] ≤
      ((C.n - D.1.card).choose 2 : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ ^ 2 := by
  let S := (Finset.univ : Finset C.Pair).filter fun p => p.1.1 ∉ D.1 ∧ p.1.2 ∉ D.1
  refine (prEvent_mono _ _ (fun b => ∃ p ∈ S, q = deriveBytes .seedGen .pair
      [(mixParts D a b p.1.1).pair p.1.2, (mixParts D a b p.1.2).pair p.1.1])
    fun b hb => ?_).trans ((prEvent_exists_finset_le_card_mul
      (ε := (2 ^ 256 : ℝ≥0∞)⁻¹ ^ 2) _ _ _ fun p hp => ?_).trans ?_)
  · obtain ⟨p, hp, e⟩ := List.mem_map.1 hb
    have hp' := (List.mem_filter.1 hp).2
    exact ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using hp'⟩, e.symm⟩
  · obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hp).2
    let cs : List (PartCoord C) := [.inr (p.1.1, p.1.2), .inr (p.1.2, p.1.1)]
    have hcs : cs.Nodup := by
      have hne : p.1.1 ≠ p.1.2 := ne_of_lt p.2
      refine List.nodup_cons.2 ⟨?_, List.nodup_singleton _⟩
      simp only [List.mem_singleton, Sum.inr.injEq, Prod.mk.injEq]
      exact fun e => hne e.1
    obtain ⟨v, hv⟩ : ∃ v : PartCoord C → Seed, ∀ b, q = deriveBytes .seedGen .pair
        [(mixParts D a b p.1.1).pair p.1.2, (mixParts D a b p.1.2).pair p.1.1] →
          ∀ c ∈ cs, coordGet c b = v c := by
      by_cases hex : ∃ b₀, q = deriveBytes .seedGen .pair
          [(mixParts D a b₀ p.1.1).pair p.1.2, (mixParts D a b₀ p.1.2).pair p.1.1]
      · obtain ⟨b₀, h₀⟩ := hex
        refine ⟨fun c => coordGet c b₀, fun b hb c hc => ?_⟩
        have e := (ThresholdLeanXmss.Dkg.SeedGeneration.deriveBytes_inj (hb.symm.trans h₀)).2
        simp only [List.cons.injEq, mixParts_pair D a _ _ h1, mixParts_pair D a _ _ h2,
          and_true] at e
        simp only [cs, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact e.1
        · exact e.2
      · exact ⟨fun _ => zeroSeed, fun b hb => absurd ⟨b, hb⟩ hex⟩
    exact (prEvent_mono _ _ _ hv).trans (prEvent_allParts_coords_eq_le cs hcs v)
  · gcongr
    exact_mod_cast card_honestPairs_le D

end Targets

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing
