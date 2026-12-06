module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.CheckEarly
public import ThresholdLeanXmssDkg.Proofs.Mpc.Views

/-!
# Weighted views at the first coin

The honest holders fix their views before the first coin. The random weights distinguish different
views up to the error bound of Goyal and Song.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ThresholdLeanXmss.Mpc (Transports)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
  {C : Committee} {E : Type} {P : Type}

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A transport with error `ε` and a bad event of probability at most `δ` of the right computation
give a transport with error `ε + δ` of the relation outside the bad event. -/
private theorem transports_add_bad {α β : Type} {ε δ : ℝ≥0∞} {Rel Rel' : α → β → Prop} {x : ProbComp α}
    {y : ProbComp β} (Bad : β → Prop) (h : Transports ε Rel x y)
    (hbad : Pr{let b ← y}[Bad b] ≤ δ) (hRel : ∀ a b, Rel a b → ¬ Bad b → Rel' a b) :
    Transports (ε + δ) Rel' x y := fun p q hpq => by
  have e := h p (fun b => q b ∨ Bad b) fun a b hab hp => by
    by_cases hb : Bad b
    · exact Or.inr hb
    · exact Or.inl (hpq a b (hRel a b hab hb) hp)
  have or : Pr{let b ← y}[q b ∨ Bad b] ≤ Pr{let b ← y}[q b] + δ :=
    (prEvent_or_le y q Bad).trans (by gcongr)
  calc Pr{let a ← x}[p a] ≤ Pr{let b ← y}[q b ∨ Bad b] + ε := e
    _ ≤ Pr{let b ← y}[q b] + δ + ε := by gcongr
    _ = Pr{let b ← y}[q b] + (ε + δ) := by rw [add_assoc, add_comm δ]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The elements `c, …, c + d - 1` of a uniform vector of `c + d` elements are at most as likely in
an event as a uniform vector of `d` elements. -/
private theorem prEvent_tail_off_le [AddCommGroup E] [SampleableType E] (c d : ℕ) (F : (Fin d → E) → Prop) :
    Pr{let v ← $ᵗ (Fin (c + d) → E)}[F fun b => v ⟨c + b, by omega⟩] ≤
      Pr{let r ← $ᵗ (Fin d → E)}[F r] := by
  refine prEvent_le_uniform_of_pads (U := Fin d → E) (Y := Fin d → E) ($ᵗ (Fin (c + d) → E))
    (fun v b => v ⟨c + b, by omega⟩) (fun u v b => v ⟨c + b, by omega⟩ + u b) F (fun u => ?_)
    fun y _ => (Equiv.addLeft fun b : Fin d => y ⟨c + b, by omega⟩).bijective
  let ext : Fin (c + d) → E := fun j => if h : c ≤ j.val then u ⟨j.val - c, by omega⟩ else 0
  rw [← SampleableType.prEvent_uniformSample_comp_of_bijective (Equiv.addRight ext).bijective
    (fun y : Fin (c + d) → E => F fun b => y ⟨c + b, by omega⟩)]
  have e : ∀ v : Fin (c + d) → E, (fun b : Fin d => (Equiv.addRight ext) v ⟨c + b, by omega⟩) =
      fun b : Fin d => v ⟨c + b, by omega⟩ + u b := fun v => funext fun b => by simp [ext]
  simp only [e]
  exact le_rfl

variable [Field E] [Algebra Bit E] (K : Constants C E) (R : Run C P)

/-- The view of term `T` of operator `k` at the cut `c`, or the empty list. -/
private def viewAt {σ : Type} (c : Cut C P (World hs C) σ) (k : C.Party) (T : C.Term) : List Bit :=
  ((c.1.2 k).map fun a => a.run.history T).getD []

/-- Two live operators of the cut `c` that hold the term have different views of it. -/
private def ViewSplit {σ : Type} (c : Cut C P (World hs C) σ) (p : C.Party × C.Party × C.Term) : Prop :=
  (c.1.2 p.1).isSome ∧ (c.1.2 p.2.1).isSome ∧ p.1 ∈ C.holders p.2.2 ∧ p.2.1 ∈ C.holders p.2.2 ∧
    viewAt c p.1 p.2.2 ≠ viewAt c p.2.1 p.2.2

/-- The event of a coin `τ` that the first split pair of the cut `c` has equal values under the
weights of `τ`. -/
private def ViewCollision {σ : Type} (N : ℕ) (c : Cut C P (World hs C) σ) (τ : List E) : Prop :=
  ∃ split : ∃ p, ViewSplit c p,
    viewValue (viewWeights N τ) (viewAt c split.choose.1 split.choose.2.2) =
      viewValue (viewWeights N τ) (viewAt c split.choose.2.1 split.choose.2.2)

/-- A run of the first coin that breaks `ViewSound` gives the event of the draws that each honest
operator is live and the coin of the draws makes the first split pair collide. -/
private theorem viewSound_bad_le_draws (real : Hash C (OracleComp (unifSpec + hs)))
    (net₀ : NetAdversary hs C E) (N : ℕ) (cR : Cut C P (World hs C) net₀.State)
    (hself : ∀ i a, cR.1.2 i = some a → a.ctx.self = i)
    (corrupt : ∀ i ∈ R.D.1, cR.1.2 i = none) :
    Pr{let b ← (cutPhase R.D (liftNet net₀) 1 (firstCoinAt (hiddenHash real R.D) K N)
      cR)}[¬ ViewSound R N b] ≤
    Pr{let x ← firstDraws K R real N cR}[AllLive R.D cR.1.2 ∧
      ViewCollision N cR (firstCoin K R N cR.1.2 x.1)] := by
  rw [cutPhase_oneRound R.D (liftNet net₀) 0 _ _ _ _
    (fun a => firstCoinAt_eq (hiddenHash real R.D) K N a) cR, StateT.run_bind]
  refine (prEvent_bind_le_prEvent_add_of_support _ _ _ _ fun x _ hp => ?_).trans (add_zero _).le
  refine le_of_eq ((prEvent_eq_zero_iff _ _).2 fun b hb hev => hp ?_)
  have e := roundRest_transports R.D net₀ (firstLoc K R real N) (firstOut K N) (firstPost K N)
    cR.1.1 cR.1.2 cR.1.2 x.1 x.1 x.2 x.2 Iff.rfl rfl rfl
    (fun a => ¬ (((∀ i, i ∉ R.D.1 → x.1 i = none) ∧ a = ((cR.1.1, fun _ => none), x.2)) ∨
      ∃ state' sent h', x.2.1 ≤ h' ∧
        a = ((state', roundState R.D (firstLoc K R real N) (firstOut K N) (firstPost K N) cR.1.2
          x.1 sent), (h', x.2.2))))
    (fun _ => False) (fun a b hab hna => hna (hab.imp (fun h => ⟨h.1, h.2.1⟩)
      fun ⟨state', sent, h', hle, ha, _⟩ => ⟨state', sent, h', hle, ha⟩))
  have shape := (prEvent_eq_zero_iff _ _).1 (le_antisymm (e.trans (le_of_eq (by
    rw [add_zero]
    exact (prEvent_eq_zero_iff _ _).2 fun _ _ h => h))) zero_le) b hb
  simp only [ViewSound, not_imp, not_forall] at hev
  obtain ⟨allB, τ, hτ, ⟨i, j, a, b', T, ha, hb', hiT, hjT, hne⟩, noDiff⟩ := hev
  rcases not_not.1 shape with ⟨_, rfl⟩ | ⟨state', sent, h', _, rfl⟩
  · simp at ha
  have entry := firstState_entry K R real N cR.1.2 x.1 sent
  have viewOf : ∀ k e, roundState R.D (firstLoc K R real N) (firstOut K N) (firstPost K N) cR.1.2
      x.1 sent k = some e → ∀ T, viewAt cR k T = e.2.2.2.history T := fun k e he T => by
    obtain ⟨hk, -, h3, -⟩ := entry k e he
    simp only [viewAt, hk, Option.map_some, Option.getD_some, h3]
  have someOf : ∀ k e, roundState R.D (firstLoc K R real N) (firstOut K N) (firstPost K N) cR.1.2
      x.1 sent k = some e → (cR.1.2 k).isSome := fun k e he => by
    rw [(entry k e he).1]
    rfl
  have live : AllLive R.D cR.1.2 := fun k hk => by
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (allB k hk)
    exact someOf k e he
  have coin : τ = firstCoin K R N cR.1.2 x.1 := by
    rw [← hτ i a ha, firstState_coin_eq K R real N cR.1.2 x.1 sent hself allB i a ha]
  have split : ∃ p, ViewSplit cR p := ⟨(i, j, T), someOf i a ha, someOf j b' hb', hiT, hjT, by
    rw [viewOf i a ha, viewOf j b' hb']
    exact hne⟩
  refine ⟨live, split, ?_⟩
  obtain ⟨si, sj, hpi, hpj, -⟩ := split.choose_spec
  have honest : ∀ k, (cR.1.2 k).isSome → k ∉ R.D.1 := fun k hk hD => by
    rw [corrupt k hD] at hk
    cases hk
  obtain ⟨a₁, ha₁⟩ := Option.isSome_iff_exists.1 (allB _ (honest _ si))
  obtain ⟨a₂, ha₂⟩ := Option.isSome_iff_exists.1 (allB _ (honest _ sj))
  by_contra hneq
  refine noDiff ⟨_, _, a₁, a₂, split.choose.2.2, ha₁, ha₂, hpi, hpj, ?_⟩
  rw [← viewOf _ a₁ ha₁, ← viewOf _ a₂ ha₂, coin]
  exact hneq

/-- **The views at the first coin.** In the emulated run the first coin breaks `ViewSound` with
probability at most `Nat.clog 2 (viewBitsOf N) / |E|` (Goyal and Song, Lemma 10). -/
private theorem viewSound_bad_le [Fintype E] [SampleableType E] (real : Hash C (OracleComp (unifSpec + hs)))
    (proper : R.Proper) (s : Sym) (pre : Program P) (path : pre ++ [.check] <+: R.program)
    (hsym : pre.symFrom Sym.start = some s) (hst : s.stage = .rerandomized)
    (net₀ : NetAdversary hs C E) (cL cR : Cut C P (World hs C) net₀.State)
    (rel : Related real R pre s cL cR) :
    Pr{let b ← (cutPhase R.D (liftNet net₀) 1 (firstCoinAt (hiddenHash real R.D) K s.tupleBits)
      cR)}[¬ ViewSound R s.tupleBits b] ≤
      (Nat.clog 2 (viewBitsOf s.tupleBits) : ℝ≥0∞) / Fintype.card E := by
  set N := s.tupleBits with hN
  set d := Nat.clog 2 (viewBitsOf N) with hd
  have hself : ∀ i a, cR.1.2 i = some a → a.ctx.self = i := fun i a ha => by
    rw [(rel.scheduleR i a ha).1]
    rfl
  refine (viewSound_bad_le_draws K R real net₀ N cR hself fun i hi => (rel.corrupt i hi).2).trans ?_
  by_cases live : AllLive R.D cR.1.2
  swap
  · exact le_of_eq_of_le ((prEvent_eq_zero_iff _ _).2 fun x _ hx => live hx.1) zero_le
  by_cases split : ∃ p, ViewSplit cR p
  swap
  · exact le_of_eq_of_le ((prEvent_eq_zero_iff _ _).2 fun x _ hx => split hx.2.1) zero_le
  set h := viewAt cR split.choose.1 split.choose.2.2 with hh
  set h' := viewAt cR split.choose.2.1 split.choose.2.2 with hh'
  obtain ⟨si, sj, hpi, hpj, hne⟩ := split.choose_spec
  have uniform := firstCoinUniform_of_padCoupling K real
    (firstPadCoupling_of_agree K real (firstHoldersAgree real K)) R proper s pre path hsym hst cL cR
    rel live fun τ => viewValue (viewWeights N τ) h = viewValue (viewWeights N τ) h'
  refine (prEvent_mono _ _ _ fun x hx => ?_).trans (uniform.trans ?_)
  · obtain ⟨-, _, eq⟩ := hx
    exact eq
  have weights : ∀ v : Fin (coins N + d) → E,
      viewWeights N (List.ofFn v) = fun b : Fin d => v ⟨coins N + b, by omega⟩ := fun v => by
    funext b
    simp only [viewWeights, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    split_ifs with hb
    · rfl
    · omega
  simp only [weights]
  obtain ⟨len, bound, lenR⟩ : ∃ len : C.Term → ℕ, (∀ T, len T ≤ s.historyBound) ∧
      ∀ i a, cR.1.2 i = some a → ∀ T, i ∈ C.holders T → (a.run.history T).length = len T := by
    obtain ⟨len, b, -, r⟩ := rel.views
    exact ⟨len, b, r⟩
  obtain ⟨e₁, he₁⟩ := Option.isSome_iff_exists.1 si
  obtain ⟨e₂, he₂⟩ := Option.isSome_iff_exists.1 sj
  have h₁ : h = e₁.run.history split.choose.2.2 := by simp only [hh, viewAt, he₁, Option.map_some,
    Option.getD_some]
  have h₂ : h' = e₂.run.history split.choose.2.2 := by simp only [hh', viewAt, he₂, Option.map_some,
    Option.getD_some]
  have static : ∀ b ∈ s.blocks, b.static = true := by
    obtain ⟨t, ht⟩ := path
    have hp := proper.1
    rw [← ht] at hp
    simp only [Program.static, List.all_append, Bool.and_eq_true] at hp
    exact blocks_static pre Sym.start s (by simp [Sym.start]) hp.1.1 hsym
  have short : len split.choose.2.2 ≤ 2 ^ d := by
    have b := bound split.choose.2.2
    unfold Sym.historyBound at b
    simp only [hst, reduceCtorEq, ↓reduceIte] at b
    rw [tupleCounts_sum s static hst] at b
    refine b.trans (le_trans ?_ (Nat.le_pow_clog one_lt_two _))
    rw [viewBitsOf]
    exact Nat.le_add_right _ _
  refine (prEvent_tail_off_le (coins N) d _).trans (prEvent_viewValue_eq_le h h' ?_ ?_ hne)
  · rw [h₁, h₂, lenR _ e₁ he₁ _ hpi, lenR _ e₂ he₂ _ hpj]
  · rw [h₁, lenR _ e₁ he₁ _ hpi]
    exact short

variable (real : Hash C (OracleComp (unifSpec + hs)))

/-- For a field with more than two elements, the view comparison bound and `checkFirst` give
`FirstViews`. -/
theorem firstViews [Fintype E] [SampleableType E] (hE : 2 < Fintype.card E) : FirstViews real K P := by
  intro R proper s pre path hsym hst net₀ cL cR rel
  have card : (0 : ℝ) < Fintype.card E := by exact_mod_cast Fintype.card_pos
  have card2 : (0 : ℝ) ≤ Fintype.card E - 2 := by
    have : (2 : ℝ) < Fintype.card E := by exact_mod_cast hE
    linarith
  refine ThresholdLeanXmss.Mpc.transports_mono (le_of_eq ?_) (fun _ _ h => h)
    (transports_add_bad (fun b => ¬ ViewSound R s.tupleBits b)
      (checkFirst K hE real R proper s pre path hsym hst net₀ cL cR rel)
      (viewSound_bad_le K R real proper s pre path hsym hst net₀ cL cR rel)
      fun _ _ h hv => ⟨h, not_not.1 hv⟩)
  rw [ENNReal.ofReal_add (div_nonneg (Nat.cast_nonneg _) card2)
    (div_nonneg (Nat.cast_nonneg _) card.le), ENNReal.ofReal_div_of_pos card,
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

end ThresholdLeanXmss.Mpc
