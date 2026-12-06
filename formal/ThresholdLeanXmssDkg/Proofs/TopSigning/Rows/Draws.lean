module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Rows.Lift

/-!
# The padded rows with read-only chains are two uniform tables
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Mpc

open EthLib.Cryptography
open EthLib.Cryptography.HashSig (ofFnInOrder)
open OracleComp OracleSpec

/-- **Draws in order with uniform laws form a uniform function.** -/
private theorem ofFnInOrder_uniform {β : Type} [SampleableType β] :
    ∀ (n : ℕ) (c : Fin n → ProbComp β), (∀ j, c j =ᵈ ($ᵗ β : ProbComp β)) →
      ((fun v : Vector β n => fun j : Fin n => v[j]) <$> ofFnInOrder n c) =ᵈ
        ($ᵗ (Fin n → β) : ProbComp (Fin n → β))
  | 0, c, _ => by
    rw [HashSig.ofFnInOrder_zero, map_pure]
    have hbij : Function.Bijective (fun (_ : Fin 0 → β) (j : Fin 0) => (#v[] : Vector β 0)[j]) :=
      ⟨fun _ _ _ => funext fun j => j.elim0, fun g => ⟨g, funext fun j => j.elim0⟩⟩
    have h := SampleableType.map_uniformSample_evalDistEq_of_bijective hbij
    rw [map_eq_bind_pure_comp] at h
    exact (EvalDistEq.bind_const _ _).symm.trans h
  | n + 1, c, hc => by
    have ih := ofFnInOrder_uniform n (fun i => c i.succ) fun i => hc i.succ
    have key : ∀ (h : β) (t : Vector β n),
        (fun j : Fin (n + 1) => ((#v[h] ++ t).cast (Nat.add_comm 1 n))[j]) =
          Fin.cons h (fun i : Fin n => t[i]) := by
      intro h t
      funext j
      refine Fin.cases ?_ (fun i => ?_) j
      · simp
      · simp [Fin.getElem_fin]
    have hbij : Function.Bijective (Function.uncurry fun (h : β) (g : Fin n → β) => (Fin.cons h g : Fin (n + 1) → β)) :=
      (Fin.consEquiv fun _ => β).bijective
    calc _ =ᵈ (c 0 >>= fun h => ((fun v : Vector β n => fun j : Fin n => v[j]) <$>
            ofFnInOrder n fun i => c i.succ) >>= fun g => pure (Fin.cons h g : Fin (n + 1) → β)) := by
          rw [HashSig.ofFnInOrder_succ]
          simp only [map_bind, map_pure, bind_map_left, key]
          exact EvalDistEq.rfl
      _ =ᵈ (($ᵗ β : ProbComp β) >>= fun h => ($ᵗ (Fin n → β) : ProbComp (Fin n → β)) >>= fun g =>
            pure (Fin.cons h g : Fin (n + 1) → β)) :=
          (EvalDistEq.bind_left (hc 0) _).trans (EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_left ih _)
      _ =ᵈ _ := SampleableType.evalDistEq_uniformSample_pair_of_bijective hbij

/-- **Rows of uniform draws form a uniform function** on the pairs of a key and a chain. -/
private theorem ofFnInOrder_uniform_rows {β : Type} [SampleableType β] (n V : ℕ) :
    ((fun v : Vector (Vector β V) n => fun p : Fin n × Fin V => v[p.1][p.2]) <$>
        ofFnInOrder n fun _ => ofFnInOrder V fun _ => ($ᵗ β : ProbComp β)) =ᵈ
      ($ᵗ (Fin n × Fin V → β) : ProbComp (Fin n × Fin V → β)) := by
  have hrow := ofFnInOrder_uniform V (fun _ => ($ᵗ β : ProbComp β)) fun _ => EvalDistEq.rfl
  have houter := ofFnInOrder_uniform n
    (fun _ => (fun v : Vector β V => fun j : Fin V => v[j]) <$> ofFnInOrder V fun _ => ($ᵗ β : ProbComp β))
    fun _ => hrow
  rw [ofFnInOrder_map, Functor.map_map] at houter
  have hcurry : Function.Bijective (Function.uncurry : (Fin n → Fin V → β) → Fin n × Fin V → β) :=
    (Equiv.curry (Fin n) (Fin V) β).symm.bijective
  refine EvalDistEq.trans ?_ ((houter.map Function.uncurry).trans
    (SampleableType.map_uniformSample_evalDistEq_of_bijective hcurry))
  rw [Functor.map_map]
  refine EvalDistEq.of_eq (congrArg (· <$> _) (funext fun v => funext fun p => ?_))
  simp [Function.uncurry]

end ThresholdLeanXmss.Dkg.TreeGeneration

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

variable {X : Type} [DecidableEq X] {Dset : Set HashInput}

/-- A byte call in `Dset`, the call that enters the log. -/
def IsLoggedCall (Dset : Set HashInput) : (DeriveSpec X).Domain → Prop
  | .inl (.inr t) => t ∈ Dset
  | _ => False

/-- A run with no logged call keeps the log. -/
private theorem deriveIdeal_run_log_noLogged {α : Type} (oa : OracleComp (DeriveSpec X) α)
    (h : IsQueryBoundP oa (IsLoggedCall Dset) 0) (s : DeriveState X) :
    ∀ z ∈ support ((simulateQ (deriveIdealImpl Dset) oa).run s), z.2.log = s.log := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a =>
    intro z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    have ht : ¬ IsLoggedCall Dset t := h.1.resolve_right (lt_irrefl 0)
    have hk : ∀ u, IsQueryBoundP (k u) (IsLoggedCall Dset) 0 := fun u => by
      simpa [ht] using h.2 u
    intro z hz
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map, StateT.run_bind, support_bind, Set.mem_iUnion, exists_prop] at hz
    obtain ⟨w, hw, hz⟩ := hz
    rw [ih w.1 (hk w.1) w.2 z hz]
    rcases t with (n | b) | x
    · simp only [deriveIdealImpl, StateT.run_mk, support_map, Set.mem_image] at hw
      obtain ⟨_, -, rfl⟩ := hw
      rfl
    · simp only [deriveIdealImpl, StateT.run_mk, support_map, Set.mem_image] at hw
      obtain ⟨_, -, rfl⟩ := hw
      have hb : b ∉ Dset := ht
      simp only [hb, ↓reduceIte]
    · simp only [deriveIdealImpl, StateT.run_mk, support_map, Set.mem_image] at hw
      obtain ⟨_, -, rfl⟩ := hw
      rfl

/-- **The drop of a read-only value.** A read-only value `a` at the state `s` with no logged call,
before a continuation `k`, has the law of `k a` from `s`, for the law of the output and of the
log. -/
theorem readOnlyAt_drop {enc : X → HashInput} {p : X → Prop} {α β : Type} {s : DeriveState {x // p x}}
    {oa : OracleComp (DeriveOverSpec X) α} {a : α} (h : ReadOnlyAt enc p Dset s oa a)
    (hlog : IsQueryBoundP (simulateQ (deriveRestrictImpl enc p) (simulateQ deriveOverImpl oa))
      (IsLoggedCall Dset) 0)
    (k : α → OracleComp (DeriveSpec {x // p x}) β) :
    (fun w => (w.1, w.2.log)) <$> (simulateQ (deriveIdealImpl Dset)
        (simulateQ (deriveRestrictImpl enc p) (simulateQ deriveOverImpl oa) >>= k)).run s =ᵈ
      (fun w => (w.1, w.2.log)) <$> (simulateQ (deriveIdealImpl Dset) (k a)).run s := by
  let _ : MeasurableSpace (β × List HashInput) := ⊤
  refine EvalDistEq.of_evalDist_eq ?_
  simp only [simulateQ_bind, StateT.run_bind, map_bind]
  refine (evalDist_bind_congr_of_support _ _
    (fun _ => (fun w => (w.1, w.2.log)) <$> (simulateQ (deriveIdealImpl Dset) (k a)).run s)
    fun z hz => ?_).trans (OracleComp.evalDist_bind_const _ _)
  obtain ⟨e1, hc, ht, -⟩ := h.mem_support hz
  have hl := deriveIdeal_run_log_noLogged _ hlog s z hz
  have hs : z.2 = s := by
    rcases z with ⟨a', ⟨c, t, l⟩⟩
    rcases s with ⟨c', t', l'⟩
    simp only at hc ht hl ⊢
    rw [hc, ht, hl]
  rw [e1, hs]

end ThresholdLeanXmss.Dkg.TreeGeneration

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput ofFnInOrder)
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

/-- The draws of one padded row with the chain end `c`. -/
private def drawRow (c : Digest) : ProbComp (Digest × Digest × Digest) := do
  let a ← $ᵗ (BitVec 128)
  let b ← $ᵗ (BitVec 128)
  pure (Tsig.lanes2 a, Tsig.lanes2 b, c)

private theorem ofFnInOrder_liftM {X : Type} {α : Type} :
    ∀ (n : ℕ) (p : Fin n → ProbComp α),
      ofFnInOrder n (fun j => (liftM (p j) : OracleComp (DeriveSpec X) α)) = liftM (ofFnInOrder n p)
  | 0, p => by simp [HashSig.ofFnInOrder_zero]
  | n + 1, p => by
    simp only [HashSig.ofFnInOrder_succ, ofFnInOrder_liftM n, liftM_bind, liftM_pure]

private theorem ofFnInOrder_evalDistEq {α : Type} :
    ∀ (n : ℕ) (c c' : Fin n → ProbComp α), (∀ j, c j =ᵈ c' j) → ofFnInOrder n c =ᵈ ofFnInOrder n c'
  | 0, _, _, _ => EvalDistEq.rfl
  | n + 1, c, c', h => by
    simp only [HashSig.ofFnInOrder_succ]
    exact (EvalDistEq.bind_left (h 0) _).trans (EvalDistEq.bind_right _ fun _ =>
      EvalDistEq.bind_left (ofFnInOrder_evalDistEq n _ _ fun i => h i.succ) _)

section Rows

variable {X : Type} [DecidableEq X] {Dset : Set HashInput}

/-- A run of a lifted draw keeps the state. -/
theorem deriveIdeal_liftM_keeps {α : Type} (p : ProbComp α) (s : DeriveState X) :
    ∀ z ∈ support ((simulateQ (deriveIdealImpl Dset) (liftM p : OracleComp (DeriveSpec X) α)).run s), z.2 = s := by
  intro z hz
  simp only [deriveIdeal_run_liftM, support_map, Set.mem_image] at hz
  obtain ⟨_, _, rfl⟩ := hz
  rfl

/-- The replacement of each entry of `ofFnInOrder` by a lifted draw, from one state that each entry
keeps. -/
private theorem deriveIdeal_ofFnInOrder_liftM_congr {β : Type} (n : ℕ) (f : Fin n → OracleComp (DeriveSpec X) β)
    (p : Fin n → ProbComp β) (s : DeriveState X)
    (h : ∀ j {γ : Type} (K : β → OracleComp (DeriveSpec X) γ),
      (fun w => (w.1, w.2.log)) <$> (simulateQ (deriveIdealImpl Dset) (f j >>= K)).run s =ᵈ
        (fun w => (w.1, w.2.log)) <$> (simulateQ (deriveIdealImpl Dset) (liftM (p j) >>= K)).run s)
    {α : Type} (K : Vector β n → OracleComp (DeriveSpec X) α) :
    (fun w => (w.1, w.2.log)) <$> (simulateQ (deriveIdealImpl Dset) (ofFnInOrder n f >>= K)).run s =ᵈ
      (fun w => (w.1, w.2.log)) <$> (simulateQ (deriveIdealImpl Dset)
        (liftM (ofFnInOrder n p) >>= K)).run s := by
  rw [← ofFnInOrder_liftM]
  exact deriveIdeal_ofFnInOrder_congr n (fun _ _ => False) (fun _ s' => s' = s) f
    (fun j => liftM (p j)) (fun j s' hs' {_} K' _ => hs' ▸ h j K') (fun _ _ _ _ h => h.elim)
    (fun _ _ _ s' hs' z hz => (deriveIdeal_liftM_keeps _ s' z hz).trans hs') K (fun _ _ _ h => h.elim) s
    fun _ => rfl

end Rows

variable {C : Committee} (D : Coalition C) (u : {n : KeyName C // Hidden D n} → Seed)
  (enc : TopX C D → HashInput) {Dset : Set HashInput}

/-- **A padded row with a read-only chain is its draws.** -/
private theorem paddedRow_drop (seeds : C.Term → Seed) (publicParam : PublicParam) (layer : Layer) (e : UInt32)
    (i : Fin V) {s : DeriveState {x : TopX C D // TopMatched D x}} {y : Digest × Digest × Digest}
    (hro : ReadOnlyAt enc (TopMatched D) Dset s
      (Tsig.F (namedOver D u) seeds (.chain layer e i ⟨0, by decide⟩) >>= rowSteps D u publicParam layer e i) y)
    (hlog : IsQueryBoundP (simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl
      (Tsig.F (namedOver D u) seeds (.chain layer e i ⟨0, by decide⟩) >>= rowSteps D u publicParam layer e i)))
      (IsLoggedCall Dset) 0)
    {β : Type} (K : Digest × Digest × Digest → OracleComp (DeriveSpec {x : TopX C D // TopMatched D x}) β) :
    (fun w => (w.1, w.2.log)) <$> (simulateQ (deriveIdealImpl Dset)
        (paddedRow D u enc seeds publicParam layer e i >>= K)).run s =ᵈ
      (fun w => (w.1, w.2.log)) <$> (simulateQ (deriveIdealImpl Dset) (liftM (drawRow y.2.2) >>= K)).run s := by
  unfold paddedRow
  rw [bind_assoc]
  refine (readOnlyAt_drop hro hlog _).trans (EvalDistEq.of_eq ?_)
  simp only [drawRow, liftM_bind, liftM_pure, bind_assoc, pure_bind]

/-- **Padded rows with read-only chains are their draws**, for the law of the output and of the
log, from the state where the chains are read-only. -/
private theorem paddedRows_drop (seeds : C.Term → Seed) (publicParam : PublicParam) (layer : Layer) (n : ℕ)
    (key : Fin n → UInt32) (c : Fin n → Fin V → Digest) (s : DeriveState {x : TopX C D // TopMatched D x})
    (hro : ∀ j i, ∃ y, ReadOnlyAt enc (TopMatched D) Dset s
      (Tsig.F (namedOver D u) seeds (.chain layer (key j) i ⟨0, by decide⟩) >>=
        rowSteps D u publicParam layer (key j) i) y ∧ y.2.2 = c j i)
    (hlog : ∀ j i, IsQueryBoundP (simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl
      (Tsig.F (namedOver D u) seeds (.chain layer (key j) i ⟨0, by decide⟩) >>=
        rowSteps D u publicParam layer (key j) i))) (IsLoggedCall Dset) 0)
    {β : Type} (K : Vector (Vector (Digest × Digest × Digest) V) n →
      OracleComp (DeriveSpec {x : TopX C D // TopMatched D x}) β) :
    (fun w => (w.1, w.2.log)) <$> (simulateQ (deriveIdealImpl Dset)
        (ofFnInOrder n (fun j => ofFnInOrder V fun i => paddedRow D u enc seeds publicParam layer (key j) i) >>=
          K)).run s =ᵈ
      (fun w => (w.1, w.2.log)) <$> (simulateQ (deriveIdealImpl Dset)
        (liftM (ofFnInOrder n fun j => ofFnInOrder V fun i => drawRow (c j i)) >>= K)).run s := by
  refine deriveIdeal_ofFnInOrder_liftM_congr _ _ _ s (fun j {_} K' => ?_) K
  refine deriveIdeal_ofFnInOrder_liftM_congr _ _ _ s (fun i {_} K'' => ?_) K'
  obtain ⟨y, hy, hc⟩ := hro j i
  rw [← hc]
  exact paddedRow_drop D u enc seeds publicParam layer (key j) i hy (hlog j i) K''

/-- **The draws of all rows are two uniform tables.** -/
private theorem drawRows_uniform (n : ℕ) (c : Fin n → Fin V → Digest) :
    ofFnInOrder n (fun j => ofFnInOrder V fun i => drawRow (c j i)) =ᵈ
      (do
        let first ← $ᵗ (Fin n × Fin V → BitVec 128)
        let second ← $ᵗ (Fin n × Fin V → BitVec 128)
        pure (Vector.ofFn fun j => Vector.ofFn fun i =>
          (Tsig.lanes2 (first (j, i)), Tsig.lanes2 (second (j, i)), c j i))) := by
  let g : Digest → BitVec 128 × BitVec 128 → Digest × Digest × Digest :=
    fun c ab => (Tsig.lanes2 ab.1, Tsig.lanes2 ab.2, c)
  let M : (Fin n × Fin V → BitVec 128 × BitVec 128) → Vector (Vector (Digest × Digest × Digest) V) n :=
    fun T => Vector.ofFn fun j => Vector.ofFn fun i => g (c j i) (T (j, i))
  have hrow : ∀ c, drawRow c = g c <$> (do
      let a ← $ᵗ (BitVec 128)
      let b ← $ᵗ (BitVec 128)
      pure (a, b)) := fun c => by
    simp [drawRow, g]
  have hpair : (do
      let a ← ($ᵗ (BitVec 128) : ProbComp (BitVec 128))
      let b ← ($ᵗ (BitVec 128) : ProbComp (BitVec 128))
      pure (a, b)) =ᵈ ($ᵗ (BitVec 128 × BitVec 128) : ProbComp _) :=
    SampleableType.evalDistEq_uniformSample_pair_of_bijective (f := Prod.mk) Function.bijective_id
  have htable : (do
      let first ← ($ᵗ (Fin n × Fin V → BitVec 128) : ProbComp _)
      let second ← ($ᵗ (Fin n × Fin V → BitVec 128) : ProbComp _)
      pure (fun p => (first p, second p))) =ᵈ ($ᵗ (Fin n × Fin V → BitVec 128 × BitVec 128) : ProbComp _) :=
    SampleableType.evalDistEq_uniformSample_pair_of_bijective
      (f := fun (first second : Fin n × Fin V → BitVec 128) p => (first p, second p))
      (Equiv.arrowProdEquivProdArrow (Fin n × Fin V) (fun _ => BitVec 128) (fun _ => BitVec 128)).symm.bijective
  calc ofFnInOrder n (fun j => ofFnInOrder V fun i => drawRow (c j i))
      = M <$> ((fun v : Vector (Vector (BitVec 128 × BitVec 128) V) n => fun p : Fin n × Fin V => v[p.1][p.2]) <$>
          ofFnInOrder n fun _ => ofFnInOrder V fun _ =>
            (do let a ← $ᵗ (BitVec 128); let b ← $ᵗ (BitVec 128); pure (a, b))) := by
        simp only [hrow, ofFnInOrder_map, Functor.map_map]
        rfl
    _ =ᵈ M <$> ((fun v : Vector (Vector (BitVec 128 × BitVec 128) V) n => fun p : Fin n × Fin V => v[p.1][p.2]) <$>
          ofFnInOrder n fun _ => ofFnInOrder V fun _ => ($ᵗ (BitVec 128 × BitVec 128) : ProbComp _)) :=
        ((ofFnInOrder_evalDistEq n _ _ fun _ => ofFnInOrder_evalDistEq V _ _ fun _ => hpair).map _).map _
    _ =ᵈ M <$> ($ᵗ (Fin n × Fin V → BitVec 128 × BitVec 128) : ProbComp _) :=
        (ofFnInOrder_uniform_rows n V).map _
    _ =ᵈ M <$> (do
          let first ← ($ᵗ (Fin n × Fin V → BitVec 128) : ProbComp _)
          let second ← ($ᵗ (Fin n × Fin V → BitVec 128) : ProbComp _)
          pure (fun p => (first p, second p))) := htable.symm.map _
    _ = _ := by
        simp only [map_bind, map_pure]
        rfl

/-- **Padded rows with read-only chains are two uniform tables**, for the law of the output and of
the log, before each continuation. -/
theorem paddedRows_uniform (seeds : C.Term → Seed) (publicParam : PublicParam) (layer : Layer) (n : ℕ)
    (key : Fin n → UInt32) (c : Fin n → Fin V → Digest) (s : DeriveState {x : TopX C D // TopMatched D x})
    (hro : ∀ j i, ∃ y, ReadOnlyAt enc (TopMatched D) Dset s
      (Tsig.F (namedOver D u) seeds (.chain layer (key j) i ⟨0, by decide⟩) >>=
        rowSteps D u publicParam layer (key j) i) y ∧ y.2.2 = c j i)
    (hlog : ∀ j i, IsQueryBoundP (simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl
      (Tsig.F (namedOver D u) seeds (.chain layer (key j) i ⟨0, by decide⟩) >>=
        rowSteps D u publicParam layer (key j) i))) (IsLoggedCall Dset) 0)
    {β : Type} (K : Vector (Vector (Digest × Digest × Digest) V) n →
      OracleComp (DeriveSpec {x : TopX C D // TopMatched D x}) β) :
    (fun w => (w.1, w.2.log)) <$> (simulateQ (deriveIdealImpl Dset)
        (ofFnInOrder n (fun j => ofFnInOrder V fun i => paddedRow D u enc seeds publicParam layer (key j) i) >>=
          K)).run s =ᵈ
      (do
        let first ← $ᵗ (Fin n × Fin V → BitVec 128)
        let second ← $ᵗ (Fin n × Fin V → BitVec 128)
        (fun w => (w.1, w.2.log)) <$> (simulateQ (deriveIdealImpl Dset) (K (Vector.ofFn fun j => Vector.ofFn fun i =>
          (Tsig.lanes2 (first (j, i)), Tsig.lanes2 (second (j, i)), c j i)))).run s) := by
  refine (paddedRows_drop D u enc seeds publicParam layer n key c s hro hlog K).trans ?_
  simp only [simulateQ_bind, StateT.run_bind, deriveIdeal_run_liftM, bind_map_left, map_bind]
  refine (EvalDistEq.bind_left (drawRows_uniform n c) _).trans ?_
  simp only [bind_assoc, pure_bind]
  exact EvalDistEq.rfl

end ThresholdLeanXmss.Dkg.TreeGeneration
