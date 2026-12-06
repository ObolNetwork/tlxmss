module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.OpeningLate

/-!
# Changes to the forger's setup table

A bound for a fresh answer at one target extends to a bounded sequence of queries and applies to
late openings of corrupt commitments.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee}

/-- The value of an answer of the byte oracle as a seed fixes the answer. -/
theorem coupleOpen_seedOfOutput_injective : Function.Injective seedOfOutput := by
  intro a b h
  exact EthLib.Cryptography.Hash.Keccak.digestEquiv.injective
    (EthLib.Cryptography.Hash.Keccak.lanes4BytesEquiv.symm.injective h)

/-- A uniform answer has a fixed seed with probability at most the reciprocal of the answer
space. -/
theorem coupleOpen_prEvent_seedOfOutput_le (c : Seed) :
    Pr{let y ← ($ᵗ HashOutput : ProbComp HashOutput)}[seedOfOutput y = c] ≤ (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  by_cases h : ∃ y₀, seedOfOutput y₀ = c
  · obtain ⟨y₀, rfl⟩ := h
    refine (prEvent_mono _ _ (fun y => y = y₀) fun y hy =>
      coupleOpen_seedOfOutput_injective hy).trans (le_of_eq ?_)
    have hc : Fintype.card HashOutput = 2 ^ 256 := by
      rw [← FinEnum.card_eq_fintypeCard]
      rfl
    rw [SampleableType.prEvent_uniformSample_eq_singleton, hc, Nat.cast_pow, Nat.cast_ofNat]
  · refine le_trans (le_of_eq ?_) zero_le
    exact prEvent_eq_zero_of_forall_not _ _ fun y hy => h ⟨y, hy⟩

/-- A hash call of the world on bytes at an input with the property `target`. -/
def CoupleOpenTargetQuery (target : HashInput → Prop) :
    (unifSpec + StreamWorld HashSpec C).Domain → Prop
  | .inr (.inl x) => target x
  | _ => False

/-- **A rare change of the own table**. From each state whose own table fails `P` and from each
cache of the byte oracle, the run of `x` ends with an own table that has `P` with
probability at most `ε`. -/
def CoupleOpenTableRare {α : Type} (P : HashSpec.QueryCache → Prop) (x : SetupM C α)
    (ε : ℝ≥0∞) : Prop :=
  ∀ (s : TableState C) (cache : HashSpec.QueryCache), ¬ P s.table →
    Pr{let z ← (simulateQ HashSpec.romImpl (x.run s)).run' cache}[P z.2.table] ≤ ε

/-- A larger error bound also bounds the change of the table predicate. -/
theorem coupleOpenTableRare_mono {α : Type} {P : HashSpec.QueryCache → Prop} {x : SetupM C α}
    {ε ε' : ℝ≥0∞} (h : CoupleOpenTableRare P x ε) (hε : ε ≤ ε') : CoupleOpenTableRare P x ε' :=
  fun s cache hs => (h s cache hs).trans hε

/-- The bound adds up along a bind. -/
theorem coupleOpenTableRare_bind {α β : Type} {P : HashSpec.QueryCache → Prop} {x : SetupM C α}
    {g : α → SetupM C β} {ε₁ ε₂ : ℝ≥0∞} (hx : CoupleOpenTableRare P x ε₁)
    (hg : ∀ a, CoupleOpenTableRare P (g a) ε₂) : CoupleOpenTableRare P (x >>= g) (ε₁ + ε₂) := by
  intro s cache hs
  rw [StateT.run_bind, simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
  refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun w => P w.1.2.table) _
    fun w _ hw => ?_).trans (add_le_add ?_ le_rfl)
  · have h := hg w.1.1 w.1.2 w.2 hw
    rwa [StateT.run'_eq] at h
  · have h := hx s cache hs
    rwa [StateT.run'_eq, prEvent_map] at h

/-- A computation whose outputs keep `P` false never makes it true. -/
theorem coupleOpenTableRare_of_support {α : Type} {P : HashSpec.QueryCache → Prop}
    {x : SetupM C α} (h : ∀ s, ¬ P s.table → ∀ z ∈ support (x.run s), ¬ P z.2.table) :
    CoupleOpenTableRare P x 0 := by
  intro s cache hs
  refine le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => h s hs z ?_)
  exact support_simulateQ_run'_subset HashSpec.romImpl (x.run s) cache hz

/-- Returning a value preserves the table. -/
theorem coupleOpenTableRare_pure {α : Type} (P : HashSpec.QueryCache → Prop) (a : α) :
    CoupleOpenTableRare (C := C) P (pure a) 0 :=
  coupleOpenTableRare_of_support fun s hs z hz => by
    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact hs

/-- Lifting a base computation preserves the forger's table. -/
theorem coupleOpenTableRare_lift {α : Type} (P : HashSpec.QueryCache → Prop)
    (x : OracleComp SetupSpec α) : CoupleOpenTableRare (C := C) P (StateT.lift x) 0 :=
  coupleOpenTableRare_of_support fun s hs z hz => by
    simp only [StateT.run_lift, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨a, -, rfl⟩ := hz
    exact hs

section World

variable (aes : Aes) (logged : Bool) (P : HashSpec.QueryCache → Prop) (target : HashInput → Prop)
  (ε : ℝ≥0∞)

/-- One call of the world on bytes. Only a fresh answer at a setup input changes the own table. -/
private theorem coupleOpenTableRare_streamCall
    (hkeep : ∀ (table : HashSpec.QueryCache) (x : HashInput) (y : HashOutput), ¬ P table →
      table x = none → ¬ target x → ¬ P (table.cacheQuery x y))
    (hfresh : ∀ (table : HashSpec.QueryCache) (x : HashInput), ¬ P table → table x = none →
      target x → Pr{let y ← ($ᵗ HashOutput : ProbComp HashOutput)}[P (table.cacheQuery x y)] ≤ ε)
    (t : (unifSpec + StreamWorld HashSpec C).Domain) :
    CoupleOpenTableRare P ((byteWorld (C := C) aes).streamCall logged t)
      (if CoupleOpenTargetQuery target t then ε else 0) := by
  rcases t with n | x | x
  · exact coupleOpenTableRare_mono (coupleOpenTableRare_lift P _) zero_le
  · change CoupleOpenTableRare P (byteCall logged (.inr x)) (if target x then ε else 0)
    by_cases hset : ∃ q : SetupQuery C, setupBytes q = x
    · intro s cache hs
      cases hx : s.table x with
      | some u =>
        refine le_trans (le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => ?_))
          zero_le
        have hz' := support_simulateQ_run'_subset HashSpec.romImpl _ cache hz
        cases logged <;>
        simp only [byteCall, hset, ite_true, tableCall, StateT.run_bind, StateT.run_mk,
          mem_support_bind_iff, support_pure, Set.mem_singleton_iff, bind_assoc,
          pure_bind, StateT.run_pure, StateT.run_modify, Bool.false_eq_true, ite_false] at hz'
        all_goals obtain ⟨w, hw, rfl⟩ := hz'
        all_goals have hw' : w ∈ support ((randomOracle x).run s.table) :=
          (mem_support_liftComp_iff (superSpec := SetupSpec) _ w).1 hw
        all_goals rw [randomOracle.run_eq, hx] at hw'
        all_goals simp only [support_pure, Set.mem_singleton_iff] at hw'
        all_goals subst hw'
        all_goals exact hs
      | none =>
        have hrun : (byteCall logged (.inr x) : SetupM C HashOutput).run s =
            (liftM ((randomOracle x).run s.table : ProbComp _) : OracleComp SetupSpec _) >>= fun w =>
              pure (w.1, (⟨w.2, s.typed, s.streams,
                if logged then s.log ++ [(x, w.1)] else s.log, s.typedLog⟩ : TableState C)) := by
          cases logged <;> simp [byteCall, hset, tableCall, StateT.run_bind, StateT.run_mk,
            StateT.run_modify]
        have hpr : Pr{let z ← (simulateQ HashSpec.romImpl
            ((byteCall logged (.inr x) : SetupM C HashOutput).run s)).run' cache}[P z.2.table] =
            Pr{let u ← ($ᵗ HashOutput : ProbComp HashOutput)}[P (s.table.cacheQuery x u)] := by
          rw [hrun, simulateQ_bind, StateT.run'_eq, StateT.run_bind,
            OracleSpec.simulateQ_romImpl_liftM_run, randomOracle.run_eq, hx]
          simp only [simulateQ_pure, StateT.run_pure, map_bind, bind_assoc, pure_bind, map_pure]
          rfl
        rw [hpr]
        split_ifs with ht
        · exact hfresh s.table x hs hx ht
        · exact le_of_eq (prEvent_eq_zero_of_forall_not _ _ fun u => hkeep s.table x u hs hx ht)
    · simp only [byteCall, hset, ite_false]
      exact coupleOpenTableRare_mono (coupleOpenTableRare_lift P _) zero_le
  · refine coupleOpenTableRare_mono (coupleOpenTableRare_of_support fun s hs z hz => ?_) zero_le
    simp only [ForgerWorld.streamCall, StateT.run_mk, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨w, -, rfl⟩ := hz
    exact hs

/-- With at most `k` calls at a target input, `P` becomes true with probability at most `k *
ε`. -/
theorem coupleOpenTableRare_simulateQ
    (hkeep : ∀ (table : HashSpec.QueryCache) (x : HashInput) (y : HashOutput), ¬ P table →
      table x = none → ¬ target x → ¬ P (table.cacheQuery x y))
    (hfresh : ∀ (table : HashSpec.QueryCache) (x : HashInput), ¬ P table → table x = none →
      target x → Pr{let y ← ($ᵗ HashOutput : ProbComp HashOutput)}[P (table.cacheQuery x y)] ≤ ε)
    {α : Type} :
    ∀ (oa : OracleComp (unifSpec + StreamWorld HashSpec C) α) (k : ℕ),
      IsQueryBoundP oa (CoupleOpenTargetQuery target) k →
        CoupleOpenTableRare P (simulateQ ((byteWorld (C := C) aes).streamCall logged) oa)
          (k * ε) := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro k _
    rw [simulateQ_pure]
    exact coupleOpenTableRare_mono (coupleOpenTableRare_pure P a) zero_le
  | query_bind t cont ih =>
    intro k hk
    rw [isQueryBoundP_query_bind_iff] at hk
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, id_map,
      OracleQuery.input_query]
    have hstep := coupleOpenTableRare_streamCall aes logged P target ε hkeep hfresh t
    by_cases ht : CoupleOpenTargetQuery target t
    · have hpos : 0 < k := hk.1.resolve_left (not_not.2 ht)
      simp only [ht, ite_true] at hstep hk
      refine coupleOpenTableRare_mono
        (coupleOpenTableRare_bind hstep fun u => ih u (k - 1) (hk.2 u)) (le_of_eq ?_)
      have hk1 : (k : ℝ≥0∞) = ((k - 1 : ℕ) : ℝ≥0∞) + 1 := by
        rw [← Nat.cast_add_one, Nat.sub_add_cancel hpos]
      rw [hk1, add_mul, one_mul, add_comm]
    · simp only [ht, ite_false] at hstep hk
      exact coupleOpenTableRare_mono
        (coupleOpenTableRare_bind hstep fun u => ih u k (hk.2 u)) (by rw [zero_add])

end World

section Late

variable {E : Type}

/-- A commit input of a corrupt sender to an honest receiver that the table `before` does not
hold. -/
def CoupleOpenLateTarget (D : Coalition C) (before : HashSpec.QueryCache) (x : HashInput) : Prop :=
  (∃ j ∈ D.1, ∃ i, i ∉ D.1 ∧ ∃ r, decodeCommit .seedGen j i x = some r) ∧ before x = none

/-- **Late opening hit**. A commitment cell absent after the commit round later holds the
digest that the corrupt sender sent to the honest receiver. -/
def CoupleOpenLateHit (D : Coalition C) (before : HashSpec.QueryCache)
    (sent : C.Party → C.Party → Option (Msg E)) (table : HashSpec.QueryCache) : Prop :=
  ∃ j ∈ D.1, ∃ i, i ∉ D.1 ∧ ∃ (x : HashInput) (r : List Seed) (y : HashOutput),
    decodeCommit .seedGen j i x = some r ∧ before x = none ∧ table x = some y ∧
      [seedOfOutput y] = Msg.hashesOf (sent j i)

/-- The reference table itself has no late opening. -/
theorem coupleOpen_not_lateHit_before (D : Coalition C) (before : HashSpec.QueryCache)
    (sent : C.Party → C.Party → Option (Msg E)) : ¬ CoupleOpenLateHit D before sent before := by
  rintro ⟨j, -, i, -, x, r, y, -, hb, hx, -⟩
  rw [hb] at hx
  cases hx

/-- Filling an empty cell outside the late targets preserves the absence of a late hit. -/
theorem coupleOpenLateHit_keep (D : Coalition C) (before : HashSpec.QueryCache)
    (sent : C.Party → C.Party → Option (Msg E)) (table : HashSpec.QueryCache) (x : HashInput)
    (y : HashOutput) (hP : ¬ CoupleOpenLateHit D before sent table) (hnew : table x = none)
    (ht : ¬ CoupleOpenLateTarget D before x) :
    ¬ CoupleOpenLateHit D before sent (table.cacheQuery x y) := by
  rintro ⟨j, hj, i, hi, x', r, y', hdec, hb, hx', hy'⟩
  by_cases hxx : x' = x
  · subst hxx
    exact ht ⟨⟨j, hj, i, hi, r, hdec⟩, hb⟩
  · rw [QueryCache.cacheQuery_of_ne _ _ hxx] at hx'
    exact hP ⟨j, hj, i, hi, x', r, y', hdec, hb, hx', hy'⟩

/-- For each corrupt sender and honest receiver, the sent commitment fixes one possible fresh
answer. -/
theorem coupleOpenLateHit_fresh (D : Coalition C) (before : HashSpec.QueryCache)
    (sent : C.Party → C.Party → Option (Msg E)) (table : HashSpec.QueryCache) (x : HashInput)
    (hP : ¬ CoupleOpenLateHit D before sent table) (hnew : table x = none) :
    Pr{let y ← ($ᵗ HashOutput : ProbComp HashOutput)}[
        CoupleOpenLateHit D before sent (table.cacheQuery x y)] ≤
      ((D.1.card * (C.n - D.1.card) : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  have hunion := prEvent_exists_finset_le_card_mul (D.1 ×ˢ (Finset.univ \ D.1))
    ($ᵗ HashOutput : ProbComp HashOutput)
    (fun p y => [seedOfOutput y] = Msg.hashesOf (sent p.1 p.2)) (ε := (2 ^ 256 : ℝ≥0∞)⁻¹)
    fun p _ => by
      by_cases hc : ∃ c, Msg.hashesOf (sent p.1 p.2) = [c]
      · obtain ⟨c, hc⟩ := hc
        refine (prEvent_mono _ _ (fun y => seedOfOutput y = c) fun y hy => ?_).trans
          (coupleOpen_prEvent_seedOfOutput_le c)
        rw [hc] at hy
        exact List.singleton_inj.1 hy
      · refine le_trans (le_of_eq (prEvent_eq_zero_of_forall_not _ _ fun y hy => ?_)) zero_le
        exact hc ⟨_, hy.symm⟩
  have hcard : (D.1 ×ˢ (Finset.univ \ D.1)).card = D.1.card * (C.n - D.1.card) := by
    rw [Finset.card_product, Finset.card_univ_sdiff, Fintype.card_fin]
  rw [hcard] at hunion
  refine (prEvent_mono _ _ _ fun y hy => ?_).trans hunion
  obtain ⟨j, hj, i, hi, x', r, y', hdec, hb, hx', hy'⟩ := hy
  by_cases hxx : x' = x
  · subst hxx
    rw [QueryCache.cacheQuery_self] at hx'
    cases hx'
    exact ⟨(j, i), Finset.mem_product.2 ⟨hj, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hi⟩⟩, hy'⟩
  · rw [QueryCache.cacheQuery_of_ne _ _ hxx] at hx'
    exact absurd ⟨j, hj, i, hi, x', r, y', hdec, hb, hx', hy'⟩ hP

end Late

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing
