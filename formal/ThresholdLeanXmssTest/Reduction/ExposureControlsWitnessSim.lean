module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedRunCommon
public import ThresholdLeanXmss.Proofs.Unforgeability.Tprf.LazyStep
public import ThresholdLeanXmss.Proofs.Unforgeability.Tprf.LayoutProof
public import ThresholdLeanXmss.Proofs.Bytes.Refinement

/-!
# The two-release witness: the simulator under fixed reads

`simRun v` runs a step of `simulator C` with coins and with the fixed reads `v` of `f`.

- `eval_none`: a share at a point with no read writes only the inputs of its own `Eval'`.
- `eval_some`: a share at a point with a read writes only inputs at that point, and the first such
  share completes the point.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.ExposureControlsWitness

open OracleComp OracleSpec
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open EthLib.Cryptography.Hash.Keccak (Lanes2 digestEquiv)
open EthLib.Base (listEquivByteArray)
open ThresholdLeanXmss.Tprf
open Tsig (Point prfInput maskInput)

variable {C : Committee}

/-! ## Runs under fixed reads -/

/-- The oracle of the simulator with coins and the fixed reads `v`. -/
def simO (v : Point → Option Digest) : QueryImpl SimulatorSpec ProbComp
  | .inl n => (unifSpec.query n : ProbComp (Fin (n + 1)))
  | .inr x => pure (v x)

/-- A step of the simulator under the fixed reads. -/
def simRun (v : Point → Option Digest) {α : Type} (p : SimulatorM C α) (s : SimulatorState C) :
    ProbComp (α × SimulatorState C) :=
  simulateQ (simO v) (p.run s)

variable (v : Point → Option Digest)

theorem simRun_pure {α : Type} (a : α) (s : SimulatorState C) : simRun v (pure a : SimulatorM C α) s = pure (a, s) := by
  simp [simRun]

theorem simRun_bind {α β : Type} (p : SimulatorM C α) (f : α → SimulatorM C β) (s : SimulatorState C) :
    simRun v (p >>= f) s = simRun v p s >>= fun z => simRun v (f z.1) z.2 := by
  simp [simRun]

theorem simRun_map {α β : Type} (g : α → β) (p : SimulatorM C α) (s : SimulatorState C) :
    simRun v (g <$> p) s = (fun z => (g z.1, z.2)) <$> simRun v p s := by
  simp [simRun]

theorem simRun_get {α : Type} (f : SimulatorState C → SimulatorM C α) (s : SimulatorState C) :
    simRun v ((MonadState.get : SimulatorM C _) >>= f) s = simRun v (f s) s := by
  simp [simRun]

theorem simRun_getState (s : SimulatorState C) : simRun v (MonadState.get : SimulatorM C _) s = pure (s, s) := by
  simp [simRun]

theorem simRun_modify (g : SimulatorState C → SimulatorState C) (s : SimulatorState C) :
    simRun v (modify g : SimulatorM C Unit) s = pure ((), g s) := by
  simp [simRun]

theorem simRun_readValue (x : Point) (s : SimulatorState C) : simRun v (readValue x) s = pure (v x, s) := by
  simp only [simRun, readValue, StateT.run_monadLift, simulateQ_bind, simulateQ_pure]
  erw [simulateQ_spec_query]
  simp [simO]

theorem support_simRun_lift {α : Type} (oa : ProbComp α) (s : SimulatorState C) (z : α × SimulatorState C)
    (hz : z ∈ support (simRun v (liftM (liftM oa : OracleComp SimulatorSpec α) : SimulatorM C α) s)) : z.2 = s := by
  simp only [simRun, StateT.run_monadLift, simulateQ_bind, simulateQ_pure, support_bind, Set.mem_iUnion,
    support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨a, -, rfl⟩ := hz
  rfl

/-! ## Tables -/

/-- A table that keeps each value of `t` and maybe has more. -/
def Ext (t t' : HashInput → Option HashOutput) : Prop := ∀ k o, t k = some o → t' k = some o

theorem Ext.trans {t t' t'' : HashInput → Option HashOutput} (h : Ext t t') (h' : Ext t' t'') : Ext t t'' :=
  fun k o hk => h' k o (h k o hk)

/-- The hash input of a PRF call. -/
abbrev pIn (seed : Seed) (x : Point) : HashInput := listEquivByteArray.symm (prfInput seed x)

/-- The hash input of a mask call. -/
abbrev mIn (key : Seed) (x : Point) (message : Message) (J : C.Quorum) : HashInput :=
  listEquivByteArray.symm (maskInput key x message J)

/-- The hash calls of the signing, read from a table. -/
def tblHash (t : HashInput → Option HashOutput) : Tsig.Hash C Id where
  lanes _ := ⟨0, 0, 0, 0⟩
  prf seed x := lowHalf ((t (pIn seed x)).getD 0)
  mask key x message J := lowHalf ((t (mIn key x message J)).getD 0)

/-- The inputs of a share of `Eval'`. -/
def EvalInputs (keys : OperatorKeys C) (p : C.Party) (J : C.Quorum) (x : Point) (ec : Message) (k : HashInput) :
    Prop :=
  (∃ T ∈ Tsig.L J p, k = pIn (keys.seed T) x) ∨ ∃ q, k = mIn (keys.pairKey q) x ec J

/-- The inputs at one point. -/
def AtPoint (x : Point) (k : HashInput) : Prop :=
  (∃ seed, k = pIn seed x) ∨ ∃ (key : Seed) (ec : Message) (J : C.Quorum), k = mIn key x ec J

theorem readHash_spec (k : HashInput) (s : SimulatorState C) (z : HashOutput × SimulatorState C)
    (hz : z ∈ support (simRun v (readHash k) s)) :
    z.2.master = s.master ∧ z.2.points = s.points ∧ z.2.completed = s.completed ∧
      z.2.table = Function.update s.table k (some z.1) ∧ ∀ o, s.table k = some o → z.1 = o := by
  unfold readHash at hz
  rw [simRun_get] at hz
  cases h : s.table k with
  | some o =>
    simp only [h, simRun_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨rfl, rfl, rfl, (Function.update_eq_self_iff.mpr h.symm).symm, fun o' h' => by simp_all⟩
  | none =>
    simp only [h, simRun_bind, bind_pure_comp, support_bind, Set.mem_iUnion] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    have := support_simRun_lift v _ s y hy
    rw [this]
    exact ⟨rfl, rfl, rfl, rfl, fun o h' => by simp at h'⟩

/-- Reads of a list of inputs. The result is the values of each later table. -/
theorem mapM_read_spec {α β γ : Type} (f : α → HashInput) (g₂ : HashOutput → γ) (g₁ : γ → β) :
    ∀ (l : List α) (s : SimulatorState C) (z : List β × SimulatorState C),
      z ∈ support (simRun v (l.mapM fun a => g₁ <$> (g₂ <$> readHash (f a))) s) →
      z.2.master = s.master ∧ z.2.points = s.points ∧ z.2.completed = s.completed ∧ Ext s.table z.2.table ∧
        (∀ k, z.2.table k ≠ s.table k → ∃ a ∈ l, k = f a) ∧
        ∀ t, Ext z.2.table t → z.1 = l.map fun a => g₁ (g₂ ((t (f a)).getD 0))
  | [], s, z, hz => by
    simp only [List.mapM_nil, simRun_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨rfl, rfl, rfl, fun _ _ h => h, fun _ h => absurd rfl h, fun _ _ => rfl⟩
  | a :: l, s, z, hz => by
    rw [List.mapM_cons, simRun_bind, mem_support_bind_iff] at hz
    obtain ⟨y₀, hy₀, hz⟩ := hz
    rw [simRun_map, simRun_map, support_map, support_map] at hy₀
    obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hy₀
    rw [simRun_bind, mem_support_bind_iff] at hz
    obtain ⟨y', hy', hz⟩ := hz
    rw [simRun_pure, mem_support_pure_iff] at hz
    subst hz
    obtain ⟨m1, p1, c1, t1, v1⟩ := readHash_spec v (f a) s y hy
    obtain ⟨m2, p2, c2, e2, d2, r2⟩ := mapM_read_spec f g₂ g₁ l y.2 y' hy'
    have e1 : Ext s.table y.2.table := fun k o hk => by
      rw [t1]
      by_cases hka : k = f a
      · subst hka; rw [v1 o hk]; simp
      · rw [Function.update_of_ne hka, hk]
    have hya : y.2.table (f a) = some y.1 := by rw [t1]; simp
    refine ⟨m2.trans m1, p2.trans p1, c2.trans c1, e1.trans e2, fun k hk => ?_, fun t ht => ?_⟩
    · by_cases h2 : y'.2.table k = y.2.table k
      · rw [h2, t1] at hk
        by_cases hka : k = f a
        · exact ⟨a, List.mem_cons_self, hka⟩
        · exact absurd (Function.update_of_ne hka _ _) hk
      · obtain ⟨b, hb, rfl⟩ := d2 k h2
        exact ⟨b, List.mem_cons_of_mem _ hb, rfl⟩
    · simp only [List.map_cons, r2 t ht, ht (f a) y.1 (e2 _ _ hya), Option.getD_some]

/-! ## A share -/

theorem eval_value (t : HashInput → Option HashOutput) (keys : OperatorKeys C) (p : C.Party) (J : C.Quorum)
    (x : Point) (ec : Message) :
    (Tsig.eval (tblHash t) (keys.withParam ⟨0, 0⟩) p J x ec).run =
      ((((C.terms.filter (· ∈ Tsig.L J p)).map fun T => lowHalf ((t (pIn (keys.seed T) x)).getD 0)) ++
        (C.parties.filter fun q => q ∈ J.1 ∧ q ≠ p).map fun q =>
          lowHalf ((t (mIn (keys.pairKey q) x ec J)).getD 0)).foldl Tsig.xor ⟨0, 0⟩) := by
  simp [Tsig.eval, tblHash, OperatorKeys.withParam]
  rfl

/-- A share of `Eval'` on the table writes only its own inputs, and its value is `Eval'` on each
later table. -/
theorem evalShare_spec (keys : OperatorKeys C) (p : C.Party) (J : C.Quorum) (x : Point) (ec : Message)
    (s : SimulatorState C) (z : Digest × SimulatorState C)
    (hz : z ∈ support (simRun v (evalShare simulatorHash keys p J x ec) s)) :
    z.2.master = s.master ∧ z.2.points = s.points ∧ z.2.completed = s.completed ∧ Ext s.table z.2.table ∧
      (∀ k, z.2.table k ≠ s.table k → EvalInputs keys p J x ec k) ∧
      ∀ t, Ext z.2.table t → z.1 = (Tsig.eval (tblHash t) (keys.withParam ⟨0, 0⟩) p J x ec).run := by
  simp only [evalShare, Tsig.eval, simulatorHash, Tsig.Hash.ofBytes, simRun_bind, simRun_pure,
    support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff, OperatorKeys.withParam] at hz
  obtain ⟨y, hy, y', hy', rfl⟩ := hz
  obtain ⟨m1, p1, c1, e1, d1, r1⟩ := mapM_read_spec v (fun T => pIn (keys.seed T) x) _ _ _ s y hy
  obtain ⟨m2, p2, c2, e2, d2, r2⟩ := mapM_read_spec v (fun q => mIn (keys.pairKey q) x ec J) _ _ _ y.2 y' hy'
  refine ⟨m2.trans m1, p2.trans p1, c2.trans c1, e1.trans e2, fun k hk => ?_, fun t ht => ?_⟩
  · by_cases h2 : y'.2.table k = y.2.table k
    · rw [h2] at hk
      obtain ⟨T, hT, rfl⟩ := d1 k hk
      exact .inl ⟨T, of_decide_eq_true (List.mem_filter.mp hT).2, rfl⟩
    · obtain ⟨q, -, rfl⟩ := d2 k h2
      exact .inr ⟨q, rfl⟩
  · rw [eval_value, r1 t (e2.trans ht), r2 t ht]
    rfl

/-! ## The completion and a share of the simulator -/

theorem EvalInputs.atPoint {keys : OperatorKeys C} {p : C.Party} {J : C.Quorum} {x : Point} {ec : Message}
    {k : HashInput} (h : EvalInputs keys p J x ec k) : AtPoint (C := C) x k := by
  rcases h with ⟨T, -, rfl⟩ | ⟨q, rfl⟩
  · exact .inl ⟨_, rfl⟩
  · exact .inr ⟨_, _, _, rfl⟩

/-- Two PRF inputs at one point with the seeds of two terms are equal only for one term. -/
theorem pIn_inj {seeds : C.Term → Seed} (hinj : Function.Injective seeds) {T T' : C.Term} {x : Point}
    (h : pIn (seeds T) x = pIn (seeds T') x) : T = T' :=
  hinj (layout.prf_injective (listEquivByteArray.symm.injective h)).1

theorem F_value (t : HashInput → Option HashOutput) (seeds : C.Term → Seed) (x : Point) :
    (Tsig.F (tblHash t) seeds x).run = (C.terms.map fun T => lowHalf ((t (pIn (seeds T) x)).getD 0)).foldl
      Tsig.xor ⟨0, 0⟩ := by
  simp [Tsig.F, tblHash]
  rfl

/-- The completion of `x` writes only PRF inputs at `x`. At a point with a free term, `F` on each
later table is `val`. -/
theorem complete_spec' (x : Point) (val : Digest) (s : SimulatorState C) (hinj : Function.Injective s.master.seeds)
    (z : Unit × SimulatorState C) (hz : z ∈ support (simRun v (complete x val) s)) :
    z.2.master = s.master ∧ z.2.points = s.points ∧ Ext s.table z.2.table ∧
      (∀ k, z.2.table k ≠ s.table k → ∃ T, k = pIn (s.master.seeds T) x) ∧
      (∀ y, y ∈ z.2.completed ↔ y = x ∨ y ∈ s.completed) ∧
      (x ∉ s.completed → (∃ T, s.table (pIn (s.master.seeds T) x) = none) →
        ∀ t, Ext z.2.table t → (Tsig.F (tblHash t) s.master.seeds x).run = val) := by
  unfold complete at hz
  rw [simRun_get] at hz
  by_cases hx : x ∈ s.completed
  · simp only [hx, ↓reduceIte, simRun_pure, mem_support_pure_iff] at hz
    subst hz
    exact ⟨rfl, rfl, fun _ _ h => h, fun _ h => absurd rfl h, fun y => ⟨Or.inr, fun h => h.elim (· ▸ hx) id⟩,
      fun h => absurd hx h⟩
  simp only [hx, ↓reduceIte] at hz
  split at hz
  · next hfind =>
    simp only [simRun_modify, mem_support_pure_iff] at hz
    subst hz
    refine ⟨rfl, rfl, fun _ _ h => h, fun _ h => absurd rfl h, fun y => List.mem_cons, fun _ ⟨T, hT⟩ => ?_⟩
    have := List.find?_eq_none.mp hfind T (Finset.mem_toList.mpr (Finset.mem_univ T))
    simp [hT] at this
  · next slack hfind =>
    have hslack : s.table (pIn (s.master.seeds slack) x) = none := by simpa using List.find?_some hfind
    have hmem : slack ∈ C.terms := List.mem_of_find?_eq_some hfind
    simp only [simulatorHash, Tsig.Hash.ofBytes, simRun_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    obtain ⟨m1, p1, c1, e1, d1, r1⟩ := mapM_read_spec v (fun T => pIn (s.master.seeds T) x) _ _ _ s y hy
    obtain ⟨y', hy', hz⟩ := hz
    have hy'2 := support_simRun_lift v _ _ y' hy'
    simp only [hy'2, simRun_modify, support_pure, Set.mem_singleton_iff, exists_eq_left] at hz
    subst hz
    have hy2 : y.2.table (pIn (s.master.seeds slack) x) = none := by
      by_contra hne
      rw [← hslack] at hne
      obtain ⟨T, hT, hTe⟩ := d1 _ hne
      exact absurd (pIn_inj hinj hTe).symm (by simpa using (List.mem_filter.mp hT).2)
    have hext : Ext y.2.table (Function.update y.2.table (pIn (s.master.seeds slack) x)
        (some (programmed (y.1.foldl Tsig.xor val) y'.1))) := fun k o hk => by
      have hk' : k ≠ pIn (s.master.seeds slack) x := by rintro rfl; simp [hy2] at hk
      rw [Function.update_of_ne hk', hk]
    refine ⟨m1, p1, e1.trans hext, fun k hk => ?_, fun y'' => by simp [c1], fun _ _ t ht => ?_⟩
    · by_cases hks : k = pIn (s.master.seeds slack) x
      · exact ⟨slack, hks⟩
      · simp only [Function.update_of_ne hks] at hk
        obtain ⟨T, -, rfl⟩ := d1 k hk
        exact ⟨T, rfl⟩
    · have hsl : t (pIn (s.master.seeds slack) x) = some (programmed (y.1.foldl Tsig.xor val) y'.1) :=
        ht _ _ (by simp)
      rw [F_value, foldl_xor_split _ slack C.terms (Finset.nodup_toList _) hmem, hsl, Option.getD_some,
        lowHalf_programmed, foldl_xor y.1 val, r1 t (hext.trans ht)]
      exact digest_xor_cancel _ _

/-- A share at a point with no read writes only the inputs of its own `Eval'`. -/
theorem eval_none (p : C.Party) (J : C.Quorum) (x : Point) (ec : Message) (hv : v x = none) (s : SimulatorState C)
    (z : Digest × SimulatorState C) (hz : z ∈ support (simRun v ((simulator C).eval p J x ec) s)) :
    z.2.master = s.master ∧ z.2.completed = s.completed ∧ Ext s.table z.2.table ∧
      (∀ k, z.2.table k ≠ s.table k → EvalInputs (s.master.keys p) p J x ec k) ∧
      ∀ t, Ext z.2.table t → z.1 = (Tsig.eval (tblHash t) ((s.master.keys p).withParam ⟨0, 0⟩) p J x ec).run := by
  simp only [simulator, simRun_bind, simRun_readValue, hv, pure_bind, simRun_modify, simRun_getState] at hz
  obtain ⟨m, -, c, e, d, r⟩ := evalShare_spec v _ p J x ec _ z hz
  exact ⟨m, c, e, d, r⟩

/-- A share at a point with the read `val` writes only inputs at the point, and it completes the
point. -/
theorem eval_some (p : C.Party) (J : C.Quorum) (x : Point) (ec : Message) {val : Digest} (hv : v x = some val)
    (s : SimulatorState C) (hinj : Function.Injective s.master.seeds) (z : Digest × SimulatorState C)
    (hz : z ∈ support (simRun v ((simulator C).eval p J x ec) s)) :
    z.2.master = s.master ∧ Ext s.table z.2.table ∧ (∀ k, z.2.table k ≠ s.table k → AtPoint (C := C) x k) ∧
      (∀ y, y ∈ z.2.completed ↔ y = x ∨ y ∈ s.completed) ∧
      (∀ t, Ext z.2.table t → z.1 = (Tsig.eval (tblHash t) ((s.master.keys p).withParam ⟨0, 0⟩) p J x ec).run) ∧
      (x ∉ s.completed → (∃ T, s.table (pIn (s.master.seeds T) x) = none) →
        ∀ t, Ext z.2.table t → (Tsig.F (tblHash t) s.master.seeds x).run = val) := by
  simp only [simulator, simRun_bind, simRun_readValue, hv, pure_bind, simRun_getState] at hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨y, hy, hz⟩ := hz
  obtain ⟨m1, -, e1, d1, c1, f1⟩ := complete_spec' v x val s hinj y hy
  obtain ⟨m2, -, c2, e2, d2, r2⟩ := evalShare_spec v _ p J x ec y.2 z hz
  rw [m1] at r2 d2
  refine ⟨m2.trans m1, e1.trans e2, fun k hk => ?_, fun y' => by rw [c2]; exact c1 y', r2,
    fun hx hfree t ht => f1 hx hfree t (e2.trans ht)⟩
  by_cases h1 : y.2.table k = s.table k
  · rw [← h1] at hk
    exact (d2 k hk).atPoint
  · obtain ⟨T, rfl⟩ := d1 k h1
    exact .inl ⟨_, rfl⟩

/-! ## One release at a fresh point -/

attribute [local instance] Tsig.digestAdd Tsig.digestZero Tsig.digestAddCommMonoid

/-- At a fresh point of the table, a share of `i`, then a share of `j` with the read `val`, then a
share of `i` with a read, combine to `val` for the quorum `{i, j}`. The point has no PRF value at a
term that `i` does not give. -/
theorem combine_release {i j : C.Party} {J : C.Quorum} (hJ : ∀ q ∈ J.1, q = i ∨ q = j) (hij : i ≠ j)
    {T₀ : C.Term} (hT₀ : T₀ ∉ Tsig.L J i) {x : Point} {ec : Message} {val val₃ : Digest}
    {v₁ v₂ v₃ : Point → Option Digest} (h₁ : v₁ x = none) (h₂ : v₂ x = some val) (h₃ : v₃ x = some val₃)
    (s : SimulatorState C) (hinj : Function.Injective s.master.seeds)
    (hfresh : s.table (pIn (s.master.seeds T₀) x) = none) (hx : x ∉ s.completed)
    {z₁ z₂ z₃ : Digest × SimulatorState C}
    (hz₁ : z₁ ∈ support (simRun v₁ ((simulator C).eval i J x ec) s))
    (hz₂ : z₂ ∈ support (simRun v₂ ((simulator C).eval j J x ec) z₁.2))
    (hz₃ : z₃ ∈ support (simRun v₃ ((simulator C).eval i J x ec) z₂.2)) :
    Tsig.combine J (Function.update (fun _ => z₂.1) i z₃.1) = val := by
  obtain ⟨m1, c1, -, d1, -⟩ := eval_none v₁ i J x ec h₁ s z₁ hz₁
  have hfree : z₁.2.table (pIn (z₁.2.master.seeds T₀) x) = none := by
    rw [m1]
    by_contra hne
    rw [← hfresh] at hne
    rcases d1 _ hne with ⟨T, hT, hTe⟩ | ⟨q, hq⟩
    · have hiT : i ∈ C.holders T := by simpa [Committee.holders] using not_mem_of_mem_L hT
      simp only [MasterKey.keys, hiT, ↓reduceIte] at hTe
      exact hT₀ (pIn_inj hinj hTe ▸ hT)
    · exact Layout.prf_ne_mask _ _ _ _ _ _ hq
  obtain ⟨m2, e2, -, c2, r2, f2⟩ := eval_some v₂ j J x ec h₂ z₁.2 (m1 ▸ hinj) z₂ hz₂
  obtain ⟨m3, e3, -, -, r3, -⟩ := eval_some v₃ i J x ec h₃ z₂.2 ((m2.trans m1) ▸ hinj) z₃ hz₃
  have hF := f2 (c1 ▸ hx) ⟨T₀, hfree⟩ z₃.2.table e3
  rw [m2, m1] at r3
  rw [m1] at r2 hF
  let dealer : Tsig.Dealer C := ⟨⟨0, 0⟩, s.master.seeds, s.master.pairKeys,
    ⟨Vector.replicate _ (Vector.replicate V ⟨0, 0⟩), ⟨0, 0⟩⟩⟩
  rw [← hF, ← Tsig.combine_eval (tblHash z₃.2.table) dealer J x ec, Tsig.combine_eq, Tsig.combine_eq]
  refine Finset.sum_congr rfl fun q hq => ?_
  rcases hJ q hq with rfl | rfl
  · rw [Function.update_self, r3 _ fun _ _ h => h]
    rfl
  · rw [Function.update_of_ne (Ne.symm hij), r2 _ e3]
    rfl

end ThresholdLeanXmss.Reduction.ExposureControlsWitness
