module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Rows.Row

/-!
# The replacement of each entry of a vector computed in order
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput ofFnInOrder)
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

section Generic

variable {X : Type} [DecidableEq X] {Dset : Set HashInput}

/-- A computation never calls a cell of `S`. -/
def NoCallIn (S : X → Prop) {α : Type} (oa : OracleComp (DeriveSpec X) α) : Prop :=
  ∀ y, S y → IsQueryBoundP oa (fun t => t = .inr y) 0

/-- **The replacement of each entry of a vector computed in order**, for the law of the output
and of the log. -/
theorem deriveIdeal_ofFnInOrder_congr {β : Type} :
    ∀ (n : ℕ) (S : Fin n → X → Prop) (Fresh : Fin n → DeriveState X → Prop)
      (f g : Fin n → OracleComp (DeriveSpec X) β),
      (∀ j s, Fresh j s → ∀ {γ : Type} (K : β → OracleComp (DeriveSpec X) γ),
        (∀ b, NoCallIn (S j) (K b)) →
        (fun w => (w.1, w.2.log)) <$> (simulateQ (deriveIdealImpl Dset) (f j >>= K)).run s =ᵈ
          (fun w => (w.1, w.2.log)) <$> (simulateQ (deriveIdealImpl Dset) (g j >>= K)).run s) →
      (∀ j j', j ≠ j' → NoCallIn (S j') (f j)) →
      (∀ j j', j ≠ j' → ∀ s, Fresh j' s →
        ∀ z ∈ support ((simulateQ (deriveIdealImpl Dset) (g j)).run s), Fresh j' z.2) →
      ∀ {α : Type} (k : Vector β n → OracleComp (DeriveSpec X) α), (∀ j t, NoCallIn (S j) (k t)) →
      ∀ s, (∀ j, Fresh j s) →
      (fun w => (w.1, w.2.log)) <$> (simulateQ (deriveIdealImpl Dset) (ofFnInOrder n f >>= k)).run s =ᵈ
        (fun w => (w.1, w.2.log)) <$> (simulateQ (deriveIdealImpl Dset) (ofFnInOrder n g >>= k)).run s
  | 0, _, _, f, g, _, _, _, _, k, _, s, _ => by
    simp only [EthLib.Cryptography.HashSig.ofFnInOrder_zero]
    exact EvalDistEq.rfl
  | n + 1, S, Fresh, f, g, hstep, hf, hg, _, k, hk, s, hs => by
    rw [EthLib.Cryptography.HashSig.ofFnInOrder_succ, EthLib.Cryptography.HashSig.ofFnInOrder_succ]
    simp only [bind_assoc, pure_bind]
    refine (hstep 0 s (hs 0) (fun h => ofFnInOrder n (fun i => f i.succ) >>= fun t =>
        k ((#v[h] ++ t).cast (Nat.add_comm 1 n)))
      (fun h y hy => isQueryBoundP_bind_zero _ _ (EthLib.Cryptography.ofFnInOrder_isQueryBoundP_zero _ _ fun i =>
        hf i.succ 0 (Fin.succ_ne_zero i) y hy) fun t => hk 0 _ y hy)).trans ?_
    refine deriveIdeal_bind_congr _ _ _ s fun z hz => ?_
    exact deriveIdeal_ofFnInOrder_congr n (fun i => S i.succ) (fun i => Fresh i.succ) (fun i => f i.succ)
      (fun i => g i.succ) (fun j s h {_} K hK => hstep j.succ s h K hK)
      (fun j j' hjj' => hf _ _ fun e => hjj' (Fin.succ_injective _ e))
      (fun j j' hjj' => hg _ _ fun e => hjj' (Fin.succ_injective _ e))
      (fun t => k ((#v[z.1] ++ t).cast (Nat.add_comm 1 n))) (fun j t => hk j.succ _) z.2
      fun j => hg 0 j.succ (Fin.succ_ne_zero j).symm s (hs _) z hz

end Generic

variable {C : Committee} (D : Coalition C) (u : {n : KeyName C // Hidden D n} → Seed)
  (enc : TopX C D → HashInput)

/-- The PRF cells of the hidden terms at the two masked points of row `i` of key `e`. -/
def RowCells (layer : Layer) (e : UInt32) (i : Fin V) (y : {x : TopX C D // TopMatched D x}) : Prop :=
  ∃ T hT, y = termCell D T hT (.chain layer e i ⟨1, by decide⟩) ∨ y = termCell D T hT (.chain layer e i ⟨2, by decide⟩)

/-- The cells of the hidden term `T₀` at the two masked points of row `i` of key `e` are fresh. -/
def RowFresh (T₀ : C.Term) (hT₀ : Hidden D (.term T₀)) (layer : Layer) (e : UInt32) (i : Fin V)
    (s : DeriveState {x : TopX C D // TopMatched D x}) : Prop :=
  s.table (termCell D T₀ hT₀ (.chain layer e i ⟨1, by decide⟩)) = none ∧
    s.table (termCell D T₀ hT₀ (.chain layer e i ⟨2, by decide⟩)) = none

/-- **A padded row** keeps the chain start and chain steps and replaces the masked values by
uniform digests. -/
def paddedRow (seeds : C.Term → Seed) (publicParam : PublicParam) (layer : Layer) (e : UInt32) (i : Fin V) :
    OracleComp (DeriveSpec {x : TopX C D // TopMatched D x}) (Digest × Digest × Digest) :=
  simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl
      (Tsig.F (namedOver D u) seeds (.chain layer e i ⟨0, by decide⟩) >>= rowSteps D u publicParam layer e i)) >>=
    fun ys => (liftM ($ᵗ (BitVec 128) : ProbComp (BitVec 128)) : OracleComp _ (BitVec 128)) >>=
    fun a => (liftM ($ᵗ (BitVec 128) : ProbComp (BitVec 128)) : OracleComp _ (BitVec 128)) >>=
    fun b => pure (Tsig.lanes2 a, Tsig.lanes2 b, ys.2.2)

variable {D}

/-- A row of the dealer calls no PRF cell of a hidden term at a point outside the row. -/
private theorem chainRowAt_noCell (seeds : C.Term → Seed) (publicParam : PublicParam) (layer : Layer) (e : UInt32)
    (i : Fin V) {x : Tsig.Point} (hx : ∀ mu, Tsig.Point.chain layer e i mu ≠ x) (T : C.Term) (hT : Hidden D (.term T)) :
    IsQueryBoundP (simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl
      (chainRowAt (namedOver D u) publicParam seeds layer e i))) (fun t => t = .inr (termCell D T hT x)) 0 := by
  rw [chainRowAt_eq]
  simp only [simulateQ_bind, simulateQ_pure]
  exact isQueryBoundP_bind_zero _ _ (namedOver_F_restrict_noCell u enc seeds (hx _) T hT) fun _ =>
    isQueryBoundP_bind_zero _ _ (namedOver_F_restrict_noCell u enc seeds (hx _) T hT) fun _ =>
      isQueryBoundP_bind_zero _ _ (namedOver_F_restrict_noCell u enc seeds (hx _) T hT) fun _ =>
        isQueryBoundP_bind_zero _ _ (rowSteps_noCell u enc _ _ _ _ _ _) fun _ => isQueryBoundP_pure _ _ _

/-- A padded row reads hidden PRF cells only at the chain start. -/
private theorem paddedRow_noCell (seeds : C.Term → Seed) (publicParam : PublicParam) (layer : Layer) (e : UInt32)
    (i : Fin V) {x : Tsig.Point} (hx : Tsig.Point.chain layer e i ⟨0, by decide⟩ ≠ x) (T : C.Term)
    (hT : Hidden D (.term T)) :
    IsQueryBoundP (paddedRow D u enc seeds publicParam layer e i) (fun t => t = .inr (termCell D T hT x)) 0 := by
  unfold paddedRow
  simp only [simulateQ_bind]
  exact isQueryBoundP_bind_zero _ _ (isQueryBoundP_bind_zero _ _
    (namedOver_F_restrict_noCell u enc seeds hx T hT) fun _ => rowSteps_noCell u enc _ _ _ _ _ _) fun _ =>
    isQueryBoundP_bind_zero _ _ (liftM_noCell _ _) fun _ =>
      isQueryBoundP_bind_zero _ _ (liftM_noCell _ _) fun _ => isQueryBoundP_pure _ _ _

/-- **The one-time pad of the rows of one key.** In the ideal world on the matched cells, with the
fresh cells of one hidden term at the masked points of each row of key `e`, the rows of the
dealer have the law of the padded rows before a continuation that never calls a PRF cell of a
hidden term at these points, for the law of the output and of the log. -/
private theorem keyRows_pad (hn : C.n ≤ 32) {w : SeedPriv C} (hu : TopPlaceholders D w u)
    (publicParam : PublicParam) (layer : Layer) (e : UInt32) (T₀ : C.Term) (hT₀ : Hidden D (.term T₀))
    {α : Type} (k : Vector (Digest × Digest × Digest) V → OracleComp (DeriveSpec {x : TopX C D // TopMatched D x}) α)
    (hk : ∀ i t, NoCallIn (RowCells D layer e i) (k t)) (s : DeriveState {x : TopX C D // TopMatched D x})
    (hs : ∀ i, RowFresh D T₀ hT₀ layer e i s) :
    (fun w => (w.1, w.2.log)) <$> (simulateQ (deriveIdealImpl (topDset D w))
        (ofFnInOrder V (fun i => simulateQ (deriveRestrictImpl enc (TopMatched D)) (simulateQ deriveOverImpl
          (chainRowAt (namedOver D u) publicParam (mergePriv D w (placePriv D u)).term layer e i))) >>= k)).run s =ᵈ
      (fun w => (w.1, w.2.log)) <$> (simulateQ (deriveIdealImpl (topDset D w))
        (ofFnInOrder V (fun i => paddedRow D u enc (mergePriv D w (placePriv D u)).term publicParam layer e i) >>=
          k)).run s := by
  refine deriveIdeal_ofFnInOrder_congr V (RowCells D layer e) (RowFresh D T₀ hT₀ layer e) _ _
    (fun i s hsi {γ} K hK => ?_) (fun i i' hii' y hy => ?_) (fun i i' hii' s hsi z hz => ?_) k hk s hs
  · have h := chainRowAt_pad u enc hn hu publicParam layer e i T₀ hT₀ K
      (fun T hT d => hK d _ ⟨T, hT, .inl rfl⟩) (fun T hT d => hK d _ ⟨T, hT, .inr rfl⟩) s hsi.1 hsi.2
    simp only [paddedRow, bind_assoc, pure_bind]
    exact h
  · obtain ⟨T, hT, hy | hy⟩ := hy <;> subst hy
    · exact chainRowAt_noCell u enc _ publicParam layer e i (fun mu e' => hii' (by cases e'; rfl)) T hT
    · exact chainRowAt_noCell u enc _ publicParam layer e i (fun mu e' => hii' (by cases e'; rfl)) T hT
  · have h₁ : Tsig.Point.chain layer e i ⟨0, by decide⟩ ≠ .chain layer e i' ⟨1, by decide⟩ := by simp
    have h₂ : Tsig.Point.chain layer e i ⟨0, by decide⟩ ≠ .chain layer e i' ⟨2, by decide⟩ := by simp
    exact ⟨(deriveIdeal_run_table_noCall _ _ (by convert paddedRow_noCell u enc _ publicParam layer e i h₁ T₀ hT₀)
        s z hz).trans hsi.1,
      (deriveIdeal_run_table_noCall _ _ (by convert paddedRow_noCell u enc _ publicParam layer e i h₂ T₀ hT₀)
        s z hz).trans hsi.2⟩

/-- **The one-time pad of the rows of a tree.** In the ideal world on the matched cells, with the
fresh cells of one hidden term at the masked points of each row of `n` distinct keys, the rows of
the dealer have the law of the padded rows before a continuation that never calls a PRF cell of a
hidden term at these points, for the law of the output and of the log. -/
theorem treeRows_pad (hn : C.n ≤ 32) {w : SeedPriv C} (hu : TopPlaceholders D w u)
    (publicParam : PublicParam) (layer : Layer) (n : ℕ) (key : Fin n → UInt32) (hkey : Function.Injective key)
    (T₀ : C.Term) (hT₀ : Hidden D (.term T₀)) {α : Type}
    (k : Vector (Vector (Digest × Digest × Digest) V) n → OracleComp (DeriveSpec {x : TopX C D // TopMatched D x}) α)
    (hk : ∀ j i t, NoCallIn (RowCells D layer (key j) i) (k t)) (s : DeriveState {x : TopX C D // TopMatched D x})
    (hs : ∀ j i, RowFresh D T₀ hT₀ layer (key j) i s) :
    (fun w => (w.1, w.2.log)) <$> (simulateQ (deriveIdealImpl (topDset D w))
        (ofFnInOrder n (fun j => ofFnInOrder V fun i => simulateQ (deriveRestrictImpl enc (TopMatched D))
          (simulateQ deriveOverImpl
            (chainRowAt (namedOver D u) publicParam (mergePriv D w (placePriv D u)).term layer (key j) i))) >>=
          k)).run s =ᵈ
      (fun w => (w.1, w.2.log)) <$> (simulateQ (deriveIdealImpl (topDset D w))
        (ofFnInOrder n (fun j => ofFnInOrder V fun i =>
          paddedRow D u enc (mergePriv D w (placePriv D u)).term publicParam layer (key j) i) >>= k)).run s := by
  have hpt : ∀ j j' i i' (mu mu' : Fin CHAIN_LENGTH), j ≠ j' →
      Tsig.Point.chain layer (key j) i mu ≠ .chain layer (key j') i' mu' := fun j j' i i' mu mu' hjj' e' => by
    simp only [Tsig.Point.chain.injEq] at e'
    exact hjj' (hkey e'.2.1)
  refine deriveIdeal_ofFnInOrder_congr n (fun j y => ∃ i, RowCells D layer (key j) i y)
    (fun j s => ∀ i, RowFresh D T₀ hT₀ layer (key j) i s) _ _
    (fun j s hsj {γ} K hK => ?_) (fun j j' hjj' y hy => ?_) (fun j j' hjj' s hsj z hz => ?_) k
    (fun j t y ⟨i, hy⟩ => hk j i t y hy) s fun j i => hs j i
  · exact keyRows_pad u enc hn hu publicParam layer (key j) T₀ hT₀ K
      (fun i t y hy => hK t y ⟨i, hy⟩) s hsj
  · obtain ⟨i', T, hT, hy | hy⟩ := hy <;> subst hy
    · exact EthLib.Cryptography.ofFnInOrder_isQueryBoundP_zero _ _ fun i =>
        chainRowAt_noCell u enc _ publicParam layer (key j) i (fun mu => hpt j j' i i' mu _ hjj') T hT
    · exact EthLib.Cryptography.ofFnInOrder_isQueryBoundP_zero _ _ fun i =>
        chainRowAt_noCell u enc _ publicParam layer (key j) i (fun mu => hpt j j' i i' mu _ hjj') T hT
  · intro i'
    have hcall : ∀ (mu : Fin CHAIN_LENGTH), IsQueryBoundP (ofFnInOrder V fun i =>
        paddedRow D u enc (mergePriv D w (placePriv D u)).term publicParam layer (key j) i)
        (fun t => t = .inr (termCell D T₀ hT₀ (.chain layer (key j') i' mu))) 0 := fun mu =>
      EthLib.Cryptography.ofFnInOrder_isQueryBoundP_zero _ _ fun i =>
        paddedRow_noCell u enc _ publicParam layer (key j) i (hpt j j' i i' _ mu hjj') T₀ hT₀
    exact ⟨(deriveIdeal_run_table_noCall _ _ (by convert hcall ⟨1, by decide⟩) s z hz).trans (hsj i').1,
      (deriveIdeal_run_table_noCall _ _ (by convert hcall ⟨2, by decide⟩) s z hz).trans (hsj i').2⟩

end ThresholdLeanXmss.Dkg.TreeGeneration
