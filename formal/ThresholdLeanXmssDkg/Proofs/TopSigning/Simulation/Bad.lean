module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Simulation.FixedDrawComparison

/-!
# The bad mass through a state map, and the ideal world on the matched cells

Agreement until bad through a state map gives one bad mass (`prEvent_simulateQ_run_bad_eq_map`).
-/

@[expose] public section

set_option autoImplicit false

open OracleComp MeasureTheory

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Mpc

attribute [local instance] Classical.propDecidable

variable {ι : Type} {spec : OracleSpec ι} {σ₁ σ₂ α : Type}
  {impl₁ : QueryImpl spec (StateT σ₁ ProbComp)} {impl₂ : QueryImpl spec (StateT σ₂ ProbComp)}
  {f : σ₁ → σ₂} {inv bad₁ : σ₁ → Prop} {bad₂ : σ₂ → Prop}

/-- **Reverse domination until bad through a state map.** If each step of `impl₂` from a mapped
state, off `bad₂`, is at most the step of `impl₁` read through `f`, off `bad₁`, then the same holds
for whole runs. -/
theorem prEvent_simulateQ_run_and_not_bad_le_map
    (h : ∀ t s, inv s → ¬ bad₁ s → ∀ Q : spec.Range t × σ₂ → Prop,
      Pr{let z ← (impl₂ t).run (f s)}[Q z ∧ ¬ bad₂ z.2] ≤
        Pr{let z ← (impl₁ t).run s}[Q (z.1, f z.2) ∧ ¬ bad₁ z.2])
    (hinv : QueryImpl.PreservesInv impl₁ inv) (hbad₂ : QueryImpl.PreservesInv impl₂ bad₂)
    (hb : ∀ s, inv s → bad₁ s → bad₂ (f s)) (oa : OracleComp spec α) (s : σ₁) (hs : inv s)
    (P : α × σ₂ → Prop) :
    Pr{let z ← (simulateQ impl₂ oa).run (f s)}[P z ∧ ¬ bad₂ z.2] ≤
      Pr{let z ← (simulateQ impl₁ oa).run s}[P (z.1, f z.2) ∧ ¬ bad₁ z.2] := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x =>
    simp only [simulateQ_pure, StateT.run_pure]
    rw [prEvent_pure, prEvent_pure]
    split_ifs with h₂ h₁
    · exact le_rfl
    · exact absurd (fun hb₁ => h₂.2 (hb s hs hb₁)) (fun hn => h₁ ⟨h₂.1, hn⟩)
    · exact zero_le
    · exact le_rfl
  | query_bind t k ih =>
    by_cases hbs : bad₁ s
    · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hz' => hz'.2
          (simulateQ_run_preservesInv impl₂ bad₂ hbad₂ _ (f s) (hb s hs hbs) z hz)]
      exact zero_le
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    let _ : MeasurableSpace (spec.Range t × σ₁) := ⊤
    let _ : MeasurableSpace (spec.Range t × σ₂) := ⊤
    rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
    let g : spec.Range t × σ₂ → ENNReal := fun y =>
      Pr{let w ← (simulateQ impl₂ (k y.1)).run y.2}[P w ∧ ¬ bad₂ w.2]
    -- The second continuation has no mass from a bad state, so the first integral only sees the
    -- step measure off `bad₂`, which the step measure of `impl₁` off `bad₁` dominates through `f`.
    have hsupp : g.support ⊆ {y | ¬ bad₂ y.2} := fun y hy hb₂ =>
      hy (prEvent_eq_zero_of_forall_mem_support _ _ fun w hw hw' =>
        hw'.2 (simulateQ_run_preservesInv impl₂ bad₂ hbad₂ _ y.2 hb₂ w hw))
    have hae : ∀ᵐ z ∂𝒟[(impl₁ t).run s], inv z.2 :=
      evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun z hz => hinv t s hs z hz
    have hμ : (𝒟[(impl₂ t).run (f s)]).restrict {y | ¬ bad₂ y.2} ≤
        Measure.map (fun z : spec.Range t × σ₁ => (z.1, f z.2))
          ((𝒟[(impl₁ t).run s]).restrict {z | ¬ bad₁ z.2}) := by
      refine Measure.le_iff.2 fun A _ => ?_
      rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
        Measure.restrict_apply MeasurableSet.of_discrete,
        Measure.restrict_apply MeasurableSet.of_discrete]
      simpa only [prEvent_eq_evalDist_of_discrete, Set.inter_def, Set.mem_ofPred_eq,
        Set.mem_preimage, Set.ofPred_mem_eq] using h t s hs hbs (· ∈ A)
    calc _ = ∫⁻ y in {y | ¬ bad₂ y.2}, g y ∂𝒟[(impl₂ t).run (f s)] :=
          (setLIntegral_eq_of_support_subset hsupp).symm
      _ ≤ ∫⁻ y, g y ∂(Measure.map (fun z : spec.Range t × σ₁ => (z.1, f z.2))
            ((𝒟[(impl₁ t).run s]).restrict {z | ¬ bad₁ z.2})) := lintegral_mono' hμ le_rfl
      _ = ∫⁻ z in {z | ¬ bad₁ z.2}, g (z.1, f z.2) ∂𝒟[(impl₁ t).run s] :=
          lintegral_map Measurable.of_discrete Measurable.of_discrete
      _ ≤ ∫⁻ z in {z | ¬ bad₁ z.2}, Pr{let w ← (simulateQ impl₁ (k z.1)).run z.2}[
            P (w.1, f w.2) ∧ ¬ bad₁ w.2] ∂𝒟[(impl₁ t).run s] :=
          setLIntegral_mono_ae Measurable.of_discrete.aemeasurable
            (hae.mono fun z hz _ => ih z.1 z.2 hz)
      _ ≤ _ := setLIntegral_le_lintegral _ _

/-- **One bad mass through a state map.** If the steps of `impl₁` and of `impl₂` agree off the bad
events through `f`, both runs keep their bad event, and `f` carries `bad₁` to `bad₂` on the
invariant, then the two runs have one bad mass. -/
private theorem prEvent_simulateQ_run_bad_eq_map
    (h : ∀ t s, inv s → ¬ bad₁ s → ∀ Q : spec.Range t × σ₂ → Prop,
      Pr{let z ← (impl₁ t).run s}[Q (z.1, f z.2) ∧ ¬ bad₁ z.2] =
        Pr{let z ← (impl₂ t).run (f s)}[Q z ∧ ¬ bad₂ z.2])
    (hinv : QueryImpl.PreservesInv impl₁ inv) (hbad₁ : QueryImpl.PreservesInv impl₁ bad₁)
    (hbad₂ : QueryImpl.PreservesInv impl₂ bad₂) (hb : ∀ s, inv s → (bad₁ s ↔ bad₂ (f s)))
    (oa : OracleComp spec α) (s : σ₁) (hs : inv s) :
    Pr{let z ← (simulateQ impl₁ oa).run s}[bad₁ z.2] =
      Pr{let z ← (simulateQ impl₂ oa).run (f s)}[bad₂ z.2] := by
  have hdom : QueryImpl.DominatedUntilBad impl₁ impl₂ f inv bad₁ := fun t s hs hbs Q =>
    (h t s hs hbs Q).trans_le (prEvent_mono _ _ _ fun _ hz => hz.1)
  have hle : Pr{let z ← (simulateQ impl₁ oa).run s}[¬ bad₁ z.2] ≤
      Pr{let z ← (simulateQ impl₂ oa).run (f s)}[¬ bad₂ z.2] := by
    refine le_trans (le_of_eq ?_)
      (hdom.prEvent_simulateQ_run_map_and_not_bad_le hinv hbad₁ oa s hs fun z => ¬ bad₂ z.2)
    refine prEvent_congr_of_support _ _ _ fun z hz => ?_
    have hz' := simulateQ_run_preservesInv impl₁ inv hinv _ s hs z hz
    exact ⟨fun hn => ⟨fun h₂ => hn ((hb z.2 hz').2 h₂), hn⟩, fun hn => hn.2⟩
  have hge : Pr{let z ← (simulateQ impl₂ oa).run (f s)}[¬ bad₂ z.2] ≤
      Pr{let z ← (simulateQ impl₁ oa).run s}[¬ bad₁ z.2] := by
    have hrev := prEvent_simulateQ_run_and_not_bad_le_map (fun t s hs hbs Q => (h t s hs hbs Q).ge)
      hinv hbad₂ (fun s hs => (hb s hs).1) oa s hs fun _ => True
    simpa only [true_and] using hrev
  have e₁ := prEvent_add_prEvent_not_eq_prEvent_true ((simulateQ impl₁ oa).run s) fun z => bad₁ z.2
  have e₂ := prEvent_add_prEvent_not_eq_prEvent_true ((simulateQ impl₂ oa).run (f s))
    fun z => bad₂ z.2
  rw [prEvent_true_eq_one] at e₁ e₂
  rw [le_antisymm hle hge] at e₁
  exact (ENNReal.add_left_inj (prEvent_ne_top _)).1 (e₁.trans e₂.symm)

section Log

open OracleSpec
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)

variable {X : Type} [DecidableEq X] {enc : X → HashInput} {Dset : Set HashInput}

/-- A byte query enters the log if its input belongs to the logged set. -/
noncomputable def deriveLogStep (Dset : Set HashInput) (t : (DeriveSpec X).Domain)
    (log : List HashInput) : List HashInput :=
  match t with
  | .inl (.inr b) => if b ∈ Dset then log ++ [b] else log
  | _ => log

/-- **The real world with a log** records byte queries in the specified set. -/
noncomputable def deriveLogImpl (enc : X → HashInput) (Dset : Set HashInput) :
    QueryImpl (DeriveSpec X) (StateT (HashSpec.QueryCache × List HashInput) ProbComp) :=
  (deriveRealImpl enc).extendState fun t _ _ _ log => deriveLogStep Dset t log

/-- A logged hidden input of the real world with a log. -/
def DeriveLogBad (enc : X → HashInput) (p : HashSpec.QueryCache × List HashInput) : Prop :=
  ∃ t ∈ p.2, ∃ x, enc x = t

omit [DecidableEq X] in
private theorem deriveLogImpl_run (t : (DeriveSpec X).Domain)
    (p : HashSpec.QueryCache × List HashInput) :
    (deriveLogImpl enc Dset t).run p =
      (fun r => (r.1, (r.2, deriveLogStep Dset t p.2))) <$> (deriveRealImpl enc t).run p.1 := by
  simp only [deriveLogImpl, QueryImpl.extendState, StateT.run_mk, bind_pure_comp]

omit [DecidableEq X] in
/-- Further calls preserve the presence of a hidden input in the real log. -/
theorem deriveLog_preservesBad :
    QueryImpl.PreservesInv (deriveLogImpl enc Dset) (DeriveLogBad enc) := by
  intro t p hp z hz
  obtain ⟨t', ht', hx⟩ := hp
  rw [deriveLogImpl_run, support_map] at hz
  obtain ⟨r, -, rfl⟩ := hz
  refine ⟨t', ?_, hx⟩
  rcases t with (n | b) | x
  · exact ht'
  · dsimp only [deriveLogStep]
    split_ifs
    · exact List.mem_append_left _ ht'
    · exact ht'
  · exact ht'

/-- Each step of the ideal world, read through the merge and the log, and off the bad event, is
the step of the real world with a log. -/
theorem deriveIdeal_agree_log (hinj : Function.Injective enc) (hD : ∀ x, enc x ∈ Dset) :
    ∀ t (s : DeriveState X), DeriveInv enc s → ¬ DeriveBad enc s →
      ∀ Q : (DeriveSpec X).Range t × (HashSpec.QueryCache × List HashInput) → Prop,
      Pr{let z ← (deriveIdealImpl Dset t).run s}[Q (z.1, (deriveMerge enc z.2, z.2.log)) ∧
          ¬ DeriveBad enc z.2] =
        Pr{let z ← (deriveLogImpl enc Dset t).run (deriveMerge enc s, s.log)}[Q z ∧
          ¬ DeriveLogBad enc z.2] := by
  intro t s _ _ Q
  rcases t with (n | t) | x
  · have h : (fun z => (z.1, (deriveMerge enc z.2, z.2.log))) <$>
          (deriveIdealImpl Dset (.inl (.inl n))).run s =
        (deriveLogImpl enc Dset (.inl (.inl n))).run (deriveMerge enc s, s.log) := by
      rw [deriveLogImpl_run]
      simp [deriveIdealImpl, deriveRealImpl, unifFwdImpl, deriveLogStep, bind_pure_comp]
    rw [← h, prEvent_map]
    rfl
  · by_cases ht : ∃ x, enc x = t
    · obtain ⟨x, rfl⟩ := ht
      have hl : ∀ z ∈ support ((deriveIdealImpl Dset (.inl (.inr (enc x)))).run s),
          DeriveBad enc z.2 := by
        intro z hz
        simp only [deriveIdealImpl, StateT.run_mk, support_map, Set.mem_image] at hz
        obtain ⟨r, -, rfl⟩ := hz
        exact ⟨enc x, by simp only [hD x, ↓reduceIte, List.mem_append, List.mem_singleton,
          or_true], x, rfl⟩
      have hr : ∀ z ∈ support ((deriveLogImpl enc Dset (.inl (.inr (enc x)))).run
          (deriveMerge enc s, s.log)), DeriveLogBad enc z.2 := by
        intro z hz
        rw [deriveLogImpl_run, support_map] at hz
        obtain ⟨r, -, rfl⟩ := hz
        exact ⟨enc x, by simp only [deriveLogStep, hD x, ↓reduceIte, List.mem_append,
          List.mem_singleton, or_true], x, rfl⟩
      rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hz' => hz'.2 (hl z hz),
        prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hz' => hz'.2 (hr z hz)]
    · have h : (fun z => (z.1, (deriveMerge enc z.2, z.2.log))) <$>
            (deriveIdealImpl Dset (.inl (.inr t))).run s =
          (deriveLogImpl enc Dset (.inl (.inr t))).run (deriveMerge enc s, s.log) := by
        have hr : (deriveRealImpl enc (.inl (.inr t))).run (deriveMerge enc s) =
            id <$> (HashSpec.randomOracle t).run (deriveMerge enc s) := by
          simp only [id_map]
          rfl
        rw [deriveLogImpl_run]
        simp only [deriveIdealImpl, StateT.run_mk, Functor.map_map]
        rw [hr, Functor.map_map]
        refine map_randomOracle_run_eq t t s.cache (deriveMerge enc s)
          (deriveMerge_of_not ht s).symm _ _ (fun u _ => rfl) fun _ u => ?_
        exact congrArg (fun c => (u, (c, deriveLogStep Dset (.inl (.inr t)) s.log)))
          (deriveMerge_cache ht s u _)
      rw [← h, prEvent_map]
      rfl
  · have h : (fun z => (z.1, (deriveMerge enc z.2, z.2.log))) <$>
          (deriveIdealImpl Dset (.inr x)).run s =
        (deriveLogImpl enc Dset (.inr x)).run (deriveMerge enc s, s.log) := by
      have hr : (deriveRealImpl enc (.inr x)).run (deriveMerge enc s) =
          id <$> (HashSpec.randomOracle (enc x)).run (deriveMerge enc s) := by
        simp only [id_map]
        rfl
      rw [deriveLogImpl_run]
      simp only [deriveIdealImpl, StateT.run_mk, Functor.map_map]
      rw [hr, Functor.map_map]
      refine map_randomOracle_run_eq x (enc x) s.table (deriveMerge enc s)
        (deriveMerge_enc hinj s x).symm _ _ (fun u _ => rfl) fun _ u => ?_
      exact congrArg (fun c => (u, (c, s.log))) (deriveMerge_table hinj s x u)
    rw [← h, prEvent_map]
    rfl

/-- **Hidden input probability** agrees in the real and ideal logs if the initial byte cache
contains no hidden input and the hidden encoding is injective. -/
theorem prEvent_deriveIdeal_bad_eq_log (hinj : Function.Injective enc) (hD : ∀ x, enc x ∈ Dset)
    (c₀ : HashSpec.QueryCache) (hc₀ : ∀ x, c₀ (enc x) = none) {α : Type}
    (oa : OracleComp (DeriveSpec X) α) :
    Pr{let z ← (simulateQ (deriveIdealImpl Dset) oa).run ⟨c₀, ∅, []⟩}[DeriveBad enc z.2] =
      Pr{let z ← (simulateQ (deriveLogImpl enc Dset) oa).run (c₀, [])}[DeriveLogBad enc z.2] := by
  have h := prEvent_simulateQ_run_bad_eq_map (f := fun s : DeriveState X => (deriveMerge enc s, s.log))
    (deriveIdeal_agree_log hinj hD) (deriveIdeal_preservesInv hD) deriveIdeal_preservesBad
    deriveLog_preservesBad (fun _ _ => Iff.rfl) oa ⟨c₀, ∅, []⟩ (Or.inr hc₀)
  rwa [deriveMerge_start c₀ hc₀] at h

end Log

section Restrict

open OracleSpec
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)

variable {X : Type} (enc : X → HashInput) (p : X → Prop)

/-- **The restricted hidden oracle** sends unmatched cells to the byte oracle at their encoded
inputs. -/
noncomputable def deriveRestrictImpl : QueryImpl (DeriveSpec X) (OracleComp (DeriveSpec {x // p x})) :=
  fun t => match t with
  | .inl t => query (spec := DeriveSpec {x // p x}) (.inl t)
  | .inr x => if h : p x then query (spec := DeriveSpec {x // p x}) (.inr ⟨x, h⟩)
      else query (spec := DeriveSpec {x // p x}) (.inl (.inr (enc x)))

/-- The real world on the cells of `p` after the restriction is the real world on all cells. -/
theorem simulateQ_deriveReal_restrict {α : Type} (oa : OracleComp (DeriveSpec X) α) :
    simulateQ (deriveRealImpl fun x : {x // p x} => enc x.1) (simulateQ (deriveRestrictImpl enc p) oa) =
      simulateQ (deriveRealImpl enc) oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    rcases t with (n | b) | x
    · simp [deriveRestrictImpl, deriveRealImpl, ih]
    · simp [deriveRestrictImpl, deriveRealImpl, ih]
    · by_cases h : p x <;> simp [deriveRestrictImpl, deriveRealImpl, h, ih]

end Restrict

section Top

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleSpec

variable {C : Committee} (D : Coalition C) (Th : HashInput → HashOutput)

/-- **A matched cell** uses a term seed for a PRF input or a pair key for a mask input. -/
def TopMatched (x : TopX C D) : Prop :=
  match x.1.1, x.2 with
  | .term _, .inl _ => True
  | .pair _, .inr _ => True
  | _, _ => False

/-- A hash call at a hidden input of the dealer on the merged keys is a call at `topEnc D v x` for
a matched cell `x`, and back. -/
theorem isHiddenCall_iff_matched (publicParam : PublicParam) (top : Tsig.TopTree) {w v : SeedPriv C}
    (t : (unifSpec + HashSpec).Domain) :
    IsHiddenCall D ⟨publicParam, (mergePriv D w v).term, (mergePriv D w v).pair, top⟩ t ↔
      ∃ x : {x // TopMatched D x}, t = Sum.inr (topEnc D v x.1) := by
  constructor
  · intro ht
    rcases t with t | input
    · exact ht.elim
    rcases ht with ⟨T, hT, x, rfl⟩ | ⟨p, hp1, hp2, x, message, J, rfl⟩
    · have h : Hidden D (.term T) := fun ⟨j, hj, hjT⟩ => hT j hj hjT
      exact ⟨⟨⟨⟨.term T, h⟩, .inl x⟩, trivial⟩,
        by simp only [topEnc, keyCell, privVal, mergePriv, h, ↓reduceIte]⟩
    · have h : Hidden D (.pair p) := ⟨hp1, hp2⟩
      exact ⟨⟨⟨⟨.pair p, h⟩, .inr (x, message, J)⟩, trivial⟩,
        by simp only [topEnc, keyCell, privVal, mergePriv, h, ↓reduceIte]⟩
  · rintro ⟨⟨⟨⟨n, hn⟩, q⟩, hm⟩, rfl⟩
    rcases n with _ | T | p <;> rcases q with x | ⟨x, message, J⟩
    · exact (hm : False).elim
    · exact (hm : False).elim
    · refine Or.inl ⟨T, fun j hj hjT => hn ⟨j, hj, hjT⟩, x, ?_⟩
      simp only [topEnc, keyCell, privVal, mergePriv, hn, ↓reduceIte]
    · exact (hm : False).elim
    · exact (hm : False).elim
    · refine Or.inr ⟨p, hn.1, hn.2, x, message, J, ?_⟩
      simp only [topEnc, keyCell, privVal, mergePriv, hn, ↓reduceIte]

/-- The real run from the base cache is at most the ideal run on the matched cells with a logged
matched hidden input, for good private values within the quorum encoding limit. -/
private theorem prEvent_run'_deriveReal_le_matched (hn : C.n ≤ 32) {w v : SeedPriv C} (hg : TopGood D w v)
    {α : Type} (oa : OracleComp (DeriveSpec (TopX C D)) α) (E : α → Prop) :
    Pr{let z ← (simulateQ (deriveRealImpl (topEnc D v)) oa).run' (baseCache Th)}[E z] ≤
      Pr{let z ← (simulateQ (deriveIdealImpl (topDset D w))
          (simulateQ (deriveRestrictImpl (topEnc D v) (TopMatched D)) oa)).run ⟨baseCache Th, ∅, []⟩}[
        E z.1 ∨ DeriveBad (fun x : {x // TopMatched D x} => topEnc D v x.1) z.2] := by
  rw [← simulateQ_deriveReal_restrict (topEnc D v) (TopMatched D) oa, StateT.run'_eq, prEvent_map]
  exact prEvent_deriveReal_le ((topEnc_injective hn hg).comp Subtype.val_injective)
    (fun x => topEnc_mem hg x.1) _ (fun x => baseCache_topEnc Th v x.1) _ (fun z => E z.1)

/-- **The matched parts bound** compares a win or a logged hidden input in the ideal forgery run
with a win or a hit in the real run with simulated parts. -/
def TopPartsMatchedStep : Prop :=
  C.n ≤ 32 → ∀ (B : TopForger HashSpec C) (publicParam : BitVec 128) (w v : SeedPriv C)
    (u : {n : KeyName C // Hidden D n} → Seed), TopPlaceholders D w u → TopGood D w v →
    Pr{let z ← (simulateQ (deriveIdealImpl (topDset D w))
        (simulateQ (deriveRestrictImpl (topEnc D v) (TopMatched D)) (simulateQ deriveOverImpl
          (forgeryBodyOver (namedOver D u) D forgerOver B publicParam
            (mergePriv D w (placePriv D u)).term (mergePriv D w (placePriv D u)).pair)))).run
        ⟨baseCache Th, ∅, []⟩}[z.1 = true ∨
          DeriveBad (fun x : {x // TopMatched D x} => topEnc D v x.1) z.2] ≤
      Pr{let y ← (simulateQ (deriveRealImpl (topEnc D v)) (simulateQ deriveOverImpl
          (partsCallBodyOver (namedOver D u) D forgerOver B publicParam
            (mergePriv D w (placePriv D u)).term (mergePriv D w (placePriv D u)).pair))).run'
          (baseCache Th)}[winOrHit (callFlags D ⟨Tsig.lanes2 publicParam, (mergePriv D w v).term,
            (mergePriv D w v).pair, y.1⟩ y.2) = true]

/-- The parts comparison on matched cells bounds the real forgery run up to a hidden query. -/
theorem topPartsNamedStep_of_matched (h : TopPartsMatchedStep D Th) : TopPartsNamedStep D Th :=
  fun hn B publicParam w v u hu hg =>
    (prEvent_run'_deriveReal_le_matched D Th hn hg _ (fun z => z = true)).trans
      (h hn B publicParam w v u hu hg)

end Top

end ThresholdLeanXmss.Dkg.TreeGeneration
