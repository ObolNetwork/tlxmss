module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Rows.Draws

/-!
# The signing top tree is read-only after its run

After the run of the signing top tree, the tree is read-only at the end state (`topTree_readOnly`),
and so are its chain ends and its root (`topTree_readOnly_parts`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput ofFnInOrder)
open OracleComp OracleSpec
open ThresholdLeanXmss.Reduction.MapMonad

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

section Bind

variable {X : Type} [DecidableEq X] {enc : X → HashInput} {p : X → Prop} {Dset : Set HashInput}

/-- **A bind of two read-only parts is read-only**, if the continuation makes no coin call. -/
private theorem readOnlyAt_bind {α β : Type} {s : DeriveState {x // p x}} {oa : OracleComp (DeriveOverSpec X) α}
    {k : α → OracleComp (DeriveOverSpec X) β} {a : α} {c : β} (h₁ : ReadOnlyAt enc p Dset s oa a)
    (hcoin : ∀ x, IsQueryBoundP (simulateQ (deriveRestrictImpl enc p) (simulateQ deriveOverImpl (k x)))
      IsDeriveCoin 0)
    (h₂ : ReadOnlyAt enc p Dset s (k a) c) : ReadOnlyAt enc p Dset s (oa >>= k) c := by
  obtain ⟨hcoin₁, z₁, hz₁, e₁, hc₁, ht₁, hl₁⟩ := h₁
  obtain ⟨l, hl⟩ := deriveIdeal_run_log (Dset := Dset) _ s hz₁
  have h₂' := h₂.mono (s' := z₁.2) ⟨fun t v h => by rw [hc₁]; exact h, fun x v h => by rw [ht₁]; exact h⟩
    fun e he => by rw [hl]; exact List.mem_append_left _ he
  obtain ⟨-, z₂, hz₂, e₂, hc₂, ht₂, hl₂⟩ := h₂'
  refine ⟨?_, z₂, ?_, e₂, hc₂.trans hc₁, ht₂.trans ht₁, fun e he => hl₁ e (hl₂ e he)⟩
  · simp only [simulateQ_bind]
    exact isQueryBoundP_bind_zero _ _ hcoin₁ fun x => hcoin x
  · simp only [simulateQ_bind, StateT.run_bind, support_bind, Set.mem_iUnion, exists_prop]
    exact ⟨z₁, hz₁, by rw [e₁]; exact hz₂⟩

/-- Each entry of a read-only vector computed in order is read-only, with its entry of the value. -/
private theorem readOnlyAt_ofFnInOrder_get {α : Type} {s : DeriveState {x // p x}} :
    ∀ {n : ℕ} {f : Fin n → OracleComp (DeriveOverSpec X) α} {v : Vector α n},
      ReadOnlyAt enc p Dset s (ofFnInOrder n f) v → ∀ i, ReadOnlyAt enc p Dset s (f i) v[i]
  | 0, _, _, _, i => i.elim0
  | n + 1, f, v, h, i => by
    rw [HashSig.ofFnInOrder_succ] at h
    obtain ⟨head, hhead, h⟩ := h.of_bind
    obtain ⟨tail, htail, h⟩ := h.of_bind
    have e := h.pure_eq
    subst e
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [Fin.getElem_fin] using hhead
    · simpa [Fin.getElem_fin] using readOnlyAt_ofFnInOrder_get htail j

end Bind

variable {C : Committee} (D : Coalition C) (u : {n : KeyName C // Hidden D n} → Seed)

/-- Building the signing top tree with named hash calls uses no coins. -/
theorem namedOver_topTree_noCoin (publicParam : PublicParam) (seeds : C.Term → Seed) :
    IsQueryBoundP (Tsig.topTree (namedOver D u) publicParam seeds) IsOverCoin 0 := by
  have e : Tsig.topTree (namedOver D u) publicParam seeds =
      (Tsig.topTree (namedOverNoCoin D u) publicParam seeds).val :=
    (topTree_map_monad (fun {β} (x : NoCallComp (DeriveOverSpec (TopX C D)) IsOverCoin β) => x.val)
      (fun _ => rfl) (fun _ _ => rfl) (namedOverNoCoin D u) publicParam seeds).symm
  rw [e]
  exact (Tsig.topTree (namedOverNoCoin D u) publicParam seeds).noCall

variable {D u} (enc : TopX C D → HashInput) (Dset : Set HashInput)

/-- **The signing top tree is read-only after its run.** -/
private theorem topTree_readOnly (publicParam : PublicParam) (seeds : C.Term → Seed)
    (s : DeriveState {x : TopX C D // TopMatched D x}) (z : Tsig.TopTree × DeriveState {x : TopX C D // TopMatched D x})
    (hz : z ∈ support ((simulateQ (deriveIdealImpl Dset) (simulateQ (deriveRestrictImpl enc (TopMatched D))
      (simulateQ deriveOverImpl (Tsig.topTree (namedOver D u) publicParam seeds)))).run s)) :
    ReadOnlyAt enc (TopMatched D) Dset z.2 (Tsig.topTree (namedOver D u) publicParam seeds) z.1 :=
  readOnlyAt_of_mem_support (isQueryBoundP_restrict_over enc _ _ (namedOver_topTree_noCoin D u publicParam seeds)) hz

/-- **The chain ends and the root of the signing top tree are read-only after its run.** -/
theorem topTree_readOnly_parts (publicParam : PublicParam) (seeds : C.Term → Seed)
    (s : DeriveState {x : TopX C D // TopMatched D x}) (z : Tsig.TopTree × DeriveState {x : TopX C D // TopMatched D x})
    (hz : z ∈ support ((simulateQ (deriveIdealImpl Dset) (simulateQ (deriveRestrictImpl enc (TopMatched D))
      (simulateQ deriveOverImpl (Tsig.topTree (namedOver D u) publicParam seeds)))).run s)) :
    (∀ b : Fin (2 ^ LAYER_HEIGHT), ReadOnlyAt enc (TopMatched D) Dset z.2
      (Tsig.chainEnds (namedOver D u) publicParam seeds .top (UInt32.ofNat b.val)) z.1.chainEnds[b]) ∧
    ReadOnlyAt enc (TopMatched D) Dset z.2
      (Tsig.treeRoot (namedOver D u) publicParam .top
        (fun e => z.1.chainEnds[e]?.getD (Vector.replicate V ⟨0, 0⟩)) 0) z.1.root := by
  obtain ⟨top, st⟩ := z
  have h := topTree_readOnly enc Dset publicParam seeds s _ hz
  unfold Tsig.topTree at h
  obtain ⟨ends, hends, h⟩ := h.of_bind
  obtain ⟨root, hroot, h⟩ := h.of_bind
  have e := h.pure_eq
  subst e
  exact ⟨fun b => readOnlyAt_ofFnInOrder_get hends b, hroot⟩

section Chain

variable {X : Type} [DecidableEq X] {enc : X → HashInput} {p : X → Prop} {Dset : Set HashInput}

/-- A pure value is read-only at each state. -/
private theorem readOnlyAt_pure {α : Type} (s : DeriveState {x // p x}) (a : α) :
    ReadOnlyAt enc p Dset s (pure a : OracleComp (DeriveOverSpec X) α) a := by
  refine ⟨?_, (a, s), ?_, rfl, rfl, rfl, fun _ he => he⟩
  · simp only [simulateQ_pure]
    exact isQueryBoundP_pure _ _ _
  · simp

end Chain

private theorem rowSteps_noCoin (publicParam : PublicParam) (layer : Layer) (e : UInt32) (i : Fin V) (f₀ : Digest) :
    IsQueryBoundP (simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl
      (rowSteps D u publicParam layer e i f₀))) IsDeriveCoin 0 := by
  refine isQueryBoundP_restrict_over enc _ _ ?_
  have hstep : ∀ mu v, IsQueryBoundP (chainStep (namedOver D u).lanes publicParam layer e i mu v) IsOverCoin 0 :=
    fun mu v => by
      unfold chainStep th
      exact isQueryBoundP_bind_zero _ _ (namedOver_lanes_noCoin D u _) fun _ => isQueryBoundP_pure _ _ _
  unfold rowSteps
  exact isQueryBoundP_bind_zero _ _ (hstep _ _) fun _ => isQueryBoundP_bind_zero _ _ (hstep _ _) fun _ =>
    isQueryBoundP_bind_zero _ _ (hstep _ _) fun _ => isQueryBoundP_pure _ _ _

/-- **The chain steps of a row are read-only** if its chain is read-only, with the chain end as the
last value. -/
private theorem rowSteps_readOnly_of_chain (publicParam : PublicParam) (layer : Layer) (e : UInt32) (i : Fin V)
    {s : DeriveState {x : TopX C D // TopMatched D x}} {v c : Digest}
    (h : ReadOnlyAt enc (TopMatched D) Dset s
      (chain (namedOver D u).lanes publicParam layer e i 0 (CHAIN_LENGTH - 1) (by decide) v) c) :
    ∃ y, ReadOnlyAt enc (TopMatched D) Dset s (rowSteps D u publicParam layer e i v) y ∧ y.2.2 = c := by
  have hc : chain (namedOver D u).lanes publicParam layer e i 0 (CHAIN_LENGTH - 1) (by decide) v =
      chainStep (namedOver D u).lanes publicParam layer e i ⟨0, by decide⟩ v >>= fun y₁ =>
        chainStep (namedOver D u).lanes publicParam layer e i ⟨1, by decide⟩ y₁ >>= fun y₂ =>
          chainStep (namedOver D u).lanes publicParam layer e i ⟨2, by decide⟩ y₂ := by
    simp only [chain]
    show Wots.chain _ 0 3 _ v = _
    simp only [Wots.chain, pure_bind, bind_assoc]
  rw [hc] at h
  obtain ⟨y₁, h₁, h⟩ := h.of_bind
  obtain ⟨y₂, h₂, h₃⟩ := h.of_bind
  have hcoin : ∀ mu w, IsQueryBoundP (simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl
      (chainStep (namedOver D u).lanes publicParam layer e i mu w))) IsDeriveCoin 0 := fun mu w => by
    refine isQueryBoundP_restrict_over enc _ _ ?_
    unfold chainStep th
    exact isQueryBoundP_bind_zero _ _ (namedOver_lanes_noCoin D u _) fun _ => isQueryBoundP_pure _ _ _
  have hpure : ∀ z : Digest × Digest × Digest, IsQueryBoundP (simulateQ (deriveRestrictImpl enc (TopMatched D))
      (simulateQ deriveOverImpl (pure z : OracleComp (DeriveOverSpec (TopX C D)) _))) IsDeriveCoin 0 := fun z => by
    simp only [simulateQ_pure]
    exact isQueryBoundP_pure _ _ _
  refine ⟨(y₁, y₂, c), ?_, rfl⟩
  unfold rowSteps
  refine readOnlyAt_bind h₁ (fun _ => ?_) (readOnlyAt_bind h₂ (fun _ => ?_)
    (readOnlyAt_bind h₃ (fun _ => hpure _) (readOnlyAt_pure _ _)))
  · simp only [simulateQ_bind]
    exact isQueryBoundP_bind_zero _ _ (hcoin _ _) fun _ => isQueryBoundP_bind_zero _ _ (hcoin _ _) fun _ => hpure _
  · simp only [simulateQ_bind]
    exact isQueryBoundP_bind_zero _ _ (hcoin _ _) fun _ => hpure _

/-- When the chain ends of a key are read-only, replay of a row reads the cached chain start and
steps and returns its chain end. -/
theorem chainEnds_readOnly_rows (publicParam : PublicParam) (seeds : C.Term → Seed) (layer : Layer) (e : UInt32)
    {s : DeriveState {x : TopX C D // TopMatched D x}} {E : Vector Digest V}
    (h : ReadOnlyAt enc (TopMatched D) Dset s (Tsig.chainEnds (namedOver D u) publicParam seeds layer e) E)
    (i : Fin V) :
    ∃ y, ReadOnlyAt enc (TopMatched D) Dset s
      (Tsig.F (namedOver D u) seeds (.chain layer e i ⟨0, by decide⟩) >>= rowSteps D u publicParam layer e i) y ∧
        y.2.2 = E[i] := by
  unfold Tsig.chainEnds at h
  obtain ⟨st, hst, h⟩ := h.of_bind
  have hch := readOnlyAt_ofFnInOrder_get h i
  unfold chainStarts at hst
  obtain ⟨P, hP, h'⟩ := hst.of_bind
  have eq := h'.pure_eq
  have hiV : i.val < 58 := i.2
  have hj := readOnlyAt_ofFnInOrder_get hP ⟨i.val / 2, by simp only [V]; omega⟩
  unfold Tsig.thresholdPrf at hj
  obtain ⟨f₁, h₁, hj⟩ := hj.of_bind
  obtain ⟨f₂, h₂, hj⟩ := hj.of_bind
  have hcoin := rowSteps_noCoin (D := D) (u := u) enc publicParam layer e i
  rcases Nat.mod_two_eq_zero_or_one i.val with hpar | hpar
  · have h₁' : ReadOnlyAt enc (TopMatched D) Dset s
        (Tsig.F (namedOver D u) seeds (.chain layer e i ⟨0, by decide⟩)) f₁ := by
      have key : ∀ k : Fin V, k = i → ReadOnlyAt enc (TopMatched D) Dset s
          (Tsig.F (namedOver D u) seeds (.chain layer e k ⟨0, by decide⟩)) f₁ →
          ReadOnlyAt enc (TopMatched D) Dset s (Tsig.F (namedOver D u) seeds (.chain layer e i ⟨0, by decide⟩)) f₁ :=
        fun k hk hk' => hk ▸ hk'
      refine key _ (Fin.ext ?_) h₁
      show 2 * (i.val / 2) = i.val
      omega
    have hsti : st[i.val] = f₁ := by
      rw [← eq]
      simp [hpar, halfOf]
      exact (congrArg (fun q : Lanes4 => (⟨q.w0, q.w1⟩ : Digest)) hj.pure_eq).symm
    have hch' : ReadOnlyAt enc (TopMatched D) Dset s
        (chain (namedOver D u).lanes publicParam layer e i 0 (CHAIN_LENGTH - 1) (by decide) f₁) E[i] := by
      convert hch
      exact hsti.symm
    obtain ⟨y, hy, hyE⟩ := rowSteps_readOnly_of_chain enc Dset publicParam layer e i hch'
    exact ⟨y, readOnlyAt_bind h₁' hcoin hy, hyE⟩
  · have h₂' : ReadOnlyAt enc (TopMatched D) Dset s
        (Tsig.F (namedOver D u) seeds (.chain layer e i ⟨0, by decide⟩)) f₂ := by
      have key : ∀ k : Fin V, k = i → ReadOnlyAt enc (TopMatched D) Dset s
          (Tsig.F (namedOver D u) seeds (.chain layer e k ⟨0, by decide⟩)) f₂ →
          ReadOnlyAt enc (TopMatched D) Dset s (Tsig.F (namedOver D u) seeds (.chain layer e i ⟨0, by decide⟩)) f₂ :=
        fun k hk hk' => hk ▸ hk'
      refine key _ (Fin.ext ?_) h₂
      show 2 * (i.val / 2) + 1 = i.val
      omega
    have hsti : st[i.val] = f₂ := by
      rw [← eq]
      simp [hpar, halfOf]
      exact (congrArg (fun q : Lanes4 => (⟨q.w2, q.w3⟩ : Digest)) hj.pure_eq).symm
    have hch' : ReadOnlyAt enc (TopMatched D) Dset s
        (chain (namedOver D u).lanes publicParam layer e i 0 (CHAIN_LENGTH - 1) (by decide) f₂) E[i] := by
      convert hch
      exact hsti.symm
    obtain ⟨y, hy, hyE⟩ := rowSteps_readOnly_of_chain enc Dset publicParam layer e i hch'
    exact ⟨y, readOnlyAt_bind h₂' hcoin hy, hyE⟩

end ThresholdLeanXmss.Dkg.TreeGeneration
