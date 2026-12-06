module

public import ThresholdLeanXmssDkg.Proofs.IdealProcess.Merkle

/-!
# Determined values and the read of the found trial

`Determined w oa a` says that `oa` gives `a` from each world above `w`, and it may read fresh values
with no use.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss
open OracleComp OracleSpec ENNReal

variable {C : Committee} {ι : Type} [DecidableEq ι] {hs : OracleSpec ι}
  [∀ t, SampleableType (hs.Range t)]

/-- **A determined value**. From each world above `w`, each result of `oa` is `a`. -/
def Determined {α : Type} (w : World hs C) (oa : OracleComp (unifSpec + StreamWorld hs C) α)
    (a : α) : Prop :=
  ∀ w', w ≤ w' → ∀ p ∈ support ((simulateQ worldImpl oa).run w'), p.1 = a

/-- A settled computation determines its result in every extending world. -/
theorem Determined.of_settled {α : Type} {w : World hs C}
    {oa : OracleComp (unifSpec + StreamWorld hs C) α} {a : α} (h : Settled w oa a) :
    Determined w oa a := by
  intro w' hw p hp
  have h' : (simulateQ worldImpl oa).run w' = pure (a, w') := h.mono hw
  rw [h'] at hp
  rw [show p = (a, w') from hp]

/-- If each stage determines its result, sequencing them determines the second result. -/
theorem Determined.bind {α β : Type} {w : World hs C}
    {x : OracleComp (unifSpec + StreamWorld hs C) α}
    {f : α → OracleComp (unifSpec + StreamWorld hs C) β} {a : α} {b : β}
    (hx : Determined w x a) (hf : Determined w (f a) b) : Determined w (x >>= f) b := by
  intro w' hw p hp
  rw [simulateQ_bind, StateT.run_bind] at hp
  obtain ⟨p₁, hp₁, hp⟩ := (mem_support_bind_iff _ _ _).1 hp
  rw [hx w' hw p₁ hp₁] at hp
  exact hf p₁.2 (hw.trans (run_support_le _ _ _ hp₁)) p hp

/-- A pure computation determines the supplied value in every world. -/
theorem Determined.pure {α : Type} (w : World hs C) (a : α) :
    Determined w (pure a : OracleComp (unifSpec + StreamWorld hs C) α) a :=
  Determined.of_settled (Settled.of_pure w a)

/-- Each result of `oa` from each world above `w` has the property `P`. -/
def Always {α : Type} (w : World hs C) (oa : OracleComp (unifSpec + StreamWorld hs C) α)
    (P : α → Prop) : Prop :=
  ∀ w', w ≤ w' → ∀ p ∈ support ((simulateQ worldImpl oa).run w'), P p.1

/-- All results of a determined computation equal its determined value. -/
theorem Always.of_determined {α : Type} {w : World hs C}
    {oa : OracleComp (unifSpec + StreamWorld hs C) α} {a : α} (h : Determined w oa a) :
    Always w oa (· = a) := h

/-- Every computation satisfies the unconditional result predicate. -/
theorem Always.true {α : Type} (w : World hs C) (oa : OracleComp (unifSpec + StreamWorld hs C) α) :
    Always w oa fun _ => True := fun _ _ _ _ => trivial

/-- A property of each intermediate result can establish a property of every continuation
result. -/
theorem Always.bind {α β : Type} {w : World hs C}
    {x : OracleComp (unifSpec + StreamWorld hs C) α}
    {f : α → OracleComp (unifSpec + StreamWorld hs C) β} {P : α → Prop} {Q : β → Prop}
    (hx : Always w x P) (hf : ∀ a, P a → Always w (f a) Q) : Always w (x >>= f) Q := by
  intro w' hw p hp
  rw [simulateQ_bind, StateT.run_bind] at hp
  obtain ⟨p₁, hp₁, hp⟩ := (mem_support_bind_iff _ _ _).1 hp
  exact hf p₁.1 (hx w' hw p₁ hp₁) p₁.2 (hw.trans (run_support_le _ _ _ hp₁)) p hp

/-- A computation whose results all give one value under `g` is determined after `g`. -/
private theorem Determined.of_always {α β : Type} {w : World hs C}
    {oa : OracleComp (unifSpec + StreamWorld hs C) α} {P : α → Prop} (h : Always w oa P)
    (g : α → β) (b : β) (hg : ∀ a, P a → g a = b) :
    Determined w (oa >>= fun a => (Pure.pure (g a) : OracleComp (unifSpec + StreamWorld hs C) β)) b :=
  fun w' hw p hp => by
    rw [simulateQ_bind, StateT.run_bind] at hp
    obtain ⟨p₁, hp₁, hp⟩ := (mem_support_bind_iff _ _ _).1 hp
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
    rw [hp]
    exact hg p₁.1 (h w' hw p₁ hp₁)

private theorem always_ofFnInOrder_go {α : Type} {n : ℕ}
    (f : Fin n → OracleComp (unifSpec + StreamWorld hs C) α) {w : World hs C}
    (P : Fin n → α → Prop) (hf : ∀ j, Always w (f j) (P j)) :
    ∀ (k : ℕ) (acc : Array α) (h : acc.size + k = n),
      (∀ (j : ℕ) (hj : j < acc.size), P ⟨j, by omega⟩ acc[j]) →
        Always w (HashSig.ofFnInOrder.go n f k acc h) fun v => ∀ j : Fin n, P j v[j]
  | 0, acc, h, hacc => by
    rw [HashSig.ofFnInOrder.go]
    intro w' _ p hp
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
    subst hp
    exact fun j => hacc j.val (by omega)
  | k + 1, acc, h, hacc => by
    rw [HashSig.ofFnInOrder.go]
    refine (hf ⟨acc.size, by omega⟩).bind fun x hx => ?_
    refine always_ofFnInOrder_go f P hf k (acc.push x) _ fun j hj => ?_
    rcases Nat.lt_or_ge j acc.size with hlt | hge
    · rw [Array.getElem_push_lt hlt]
      exact hacc j hlt
    · have e : j = acc.size := by simp at hj; omega
      subst e
      simpa using hx

/-- A vector in order of entries with properties has each property at its entry. -/
private theorem Always.ofFnInOrder {α : Type} {n : ℕ}
    {f : Fin n → OracleComp (unifSpec + StreamWorld hs C) α} {w : World hs C}
    {P : Fin n → α → Prop} (hf : ∀ j, Always w (f j) (P j)) :
    Always w (HashSig.ofFnInOrder n f) fun v => ∀ j : Fin n, P j v[j] :=
  always_ofFnInOrder_go f P hf n _ (by simp) fun j hj => absurd hj (by simp)

/-- A determined computation in front of a continuation is its value. -/
theorem prEvent_law_bind_of_determined {α β : Type} {w : World hs C}
    {oa : OracleComp (unifSpec + StreamWorld hs C) α} {a : α} (h : Determined w oa a)
    (k : α → OracleComp (unifSpec + StreamWorld hs C) β) (q : β → Prop) :
    Pr{let z ← law (oa >>= k) w}[q z] = Pr{let z ← law (k a) w}[q z] := by
  rw [prEvent_law_bind_congr_support oa k (fun _ => k a) w q fun p hp => by
    rw [h w le_rfl p hp]]
  exact prEvent_law_drop_all q oa (k a) w

/-- After a search that finds the trial `k` with the value `x`, the test of `k` is settled. -/
theorem Settled.test_of_findFirst {κ β : Type} (trial : ℕ → κ)
    (test : κ → OracleComp (unifSpec + StreamWorld hs C) (Option β))
    (hq : ∀ k, AllQueriesSatisfy (test k) (IsWorldHash hs C)) :
    ∀ (fuel c : ℕ) (w : World hs C) (z : Option (κ × β) × World hs C),
      z ∈ support ((simulateQ worldImpl (Wots.findFirst trial test c fuel)).run w) →
        ∀ k x, z.1 = some (k, x) → Settled z.2 (test k) (some x)
  | 0, c, w, z, hz, k, x, hk => by
    rw [Wots.findFirst] at hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rw [hz] at hk
    exact absurd hk (by simp)
  | fuel + 1, c, w, z, hz, k, x, hk => by
    rw [Wots.findFirst, simulateQ_bind, StateT.run_bind] at hz
    obtain ⟨p, hp, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
    rcases p with ⟨_ | x', w₁⟩
    · exact Settled.test_of_findFirst trial test hq fuel (c + 1) w₁ z hz k x hk
    · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      rw [hz] at hk ⊢
      simp only [Option.some.injEq, Prod.mk.injEq] at hk
      obtain ⟨rfl, rfl⟩ := hk
      exact (replays_of_allQueries (hq (trial c)) w _ hp).2

/-- A result property also establishes each of its logical consequences. -/
theorem Always.imp {α : Type} {w : World hs C} {oa : OracleComp (unifSpec + StreamWorld hs C) α}
    {P Q : α → Prop} (h : Always w oa P) (hPQ : ∀ a, P a → Q a) : Always w oa Q :=
  fun w' hw p hp => hPQ _ (h w' hw p hp)

section Open

open ThresholdLeanXmss.Dkg.TreeGeneration EthLib.Cryptography.Xmss.Constants

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable (H : Tsig.Hash C (OracleComp (unifSpec + StreamWorld hs C))) (seeds : C.Term → Seed)

/-- The opened value at position `mu` of a row with the chain values `y` and the masks `f₁`, `f₂`
unmasks to `y mu`. -/
private theorem unmask_eq_of_opened (y : ℕ → Digest) (f₁ f₂ o : Digest) (mu : Fin CHAIN_LENGTH)
    (opened : (mu.val = 0 → o = y 0) ∧ (mu.val = 1 → o = f₁) ∧ (mu.val = 2 → o = f₂)) :
    Tsig.unmask (Tsig.xor (y 1) f₁, Tsig.xor (y 2) f₂, y 3) mu o = y mu.val := by
  obtain ⟨mu, hmu⟩ := mu
  have h4 : mu < 4 := hmu
  obtain ⟨o0, o1, o2⟩ := opened
  interval_cases mu
  · simp only [Tsig.unmask]
    exact o0 rfl
  · simp only [Tsig.unmask, o1 rfl, xor_xor_self]
  · simp only [Tsig.unmask, o2 rfl, xor_xor_self]
  · rfl

/-- With settled rows for the top key, `topLayerSign` produces the chain values at the
positions of the chosen codeword. -/
theorem determined_topOpenAfter {w : World hs C} (top : GenTree) (b : Fin (2 ^ LAYER_HEIGHT))
    (randomizer : Randomizer) (x : Vector (Fin CHAIN_LENGTH) V) (y : Fin V → ℕ → Digest)
    (f₁ f₂ : Fin V → Digest)
    (h₀ : ∀ l, Settled w (Tsig.F H seeds (.chain .top (topKey b) l ⟨0, by decide⟩)) (y l 0))
    (h₁ : ∀ l, Settled w (Tsig.F H seeds (.chain .top (topKey b) l ⟨1, by decide⟩)) (f₁ l))
    (h₂ : ∀ l, Settled w (Tsig.F H seeds (.chain .top (topKey b) l ⟨2, by decide⟩)) (f₂ l))
    (hrow : ∀ l, top.cpk[b][l] = (Tsig.xor (y l 1) (f₁ l), Tsig.xor (y l 2) (f₂ l), y l 3)) :
    Determined w (topOpenAfter H seeds top b (some (randomizer, x)))
      (some (randomizer, Vector.ofFn fun l => y l x[l].val)) := by
  have cells : ∀ (l : Fin V) (mu : Fin CHAIN_LENGTH),
      Always w (Tsig.F H seeds (.chain .top (topKey b) l mu)) fun o =>
        (mu.val = 0 → o = y l 0) ∧ (mu.val = 1 → o = f₁ l) ∧ (mu.val = 2 → o = f₂ l) := by
    intro l mu
    obtain ⟨mu, hmu⟩ := mu
    have h4 : mu < 4 := hmu
    interval_cases mu
    · exact (Always.of_determined (Determined.of_settled (h₀ l))).imp fun o h =>
        ⟨fun _ => h, by simp, by simp⟩
    · exact (Always.of_determined (Determined.of_settled (h₁ l))).imp fun o h =>
        ⟨by simp, fun _ => h, by simp⟩
    · exact (Always.of_determined (Determined.of_settled (h₂ l))).imp fun o h =>
        ⟨by simp, by simp, fun _ => h⟩
    · exact (Always.true w _).imp fun o _ => ⟨by simp, by simp, by simp⟩
  unfold topOpenAfter
  refine Determined.of_always (Always.ofFnInOrder fun l => cells l x[l]) _ _ fun opened hopened => ?_
  have hv : (Vector.ofFn fun l : Fin V => Tsig.unmask top.cpk[b][l] x[l] opened[l]) =
      Vector.ofFn fun l => y l x[l].val := by
    refine congrArg Vector.ofFn (funext fun l => ?_)
    rw [hrow l]
    exact unmask_eq_of_opened (y l) (f₁ l) (f₂ l) _ _ (hopened l)
  rw [hv]

/-- With settled rows for the top key, `otsSign` produces the chain values at the positions of
the chosen codeword. -/
theorem determined_otsOpenAfter {w : World hs C} (publicParam : PublicParam)
    (b : Fin (2 ^ LAYER_HEIGHT)) (randomizer : Randomizer) (x : Vector (Fin CHAIN_LENGTH) V)
    (y : Fin V → ℕ → Digest)
    (h₀ : ∀ l, Settled w (Tsig.F H seeds (.chain .top (topKey b) l ⟨0, by decide⟩)) (y l 0))
    (steps : ∀ l (k : Fin (CHAIN_LENGTH - 1)),
      Settled w (chainStep H.lanes publicParam .top (topKey b) l k (y l k)) (y l (k.val + 1))) :
    Determined w (otsOpenAfter H publicParam seeds b (some (randomizer, x)))
      (some (randomizer, Vector.ofFn fun l => y l x[l].val)) := by
  have hpairs : ∀ j : Fin (V / 2), Determined w
      (Tsig.thresholdPrf H seeds publicParam (.prf .top (topKey b) j) #[])
      ⟨(y ⟨2 * j.val, by have := j.isLt; simp only [V] at *; omega⟩ 0).lo,
        (y ⟨2 * j.val, by have := j.isLt; simp only [V] at *; omega⟩ 0).hi,
        (y ⟨2 * j.val + 1, by have := j.isLt; simp only [V] at *; omega⟩ 0).lo,
        (y ⟨2 * j.val + 1, by have := j.isLt; simp only [V] at *; omega⟩ 0).hi⟩ := fun j =>
    (Determined.of_settled (h₀ _)).bind
      ((Determined.of_settled (h₀ _)).bind (Determined.pure w _))
  have hstarts : Determined w (chainStarts publicParam (Tsig.thresholdPrf H seeds) .top (topKey b))
      (Vector.ofFn fun l => y l 0) := by
    unfold chainStarts
    refine Determined.of_always (Always.ofFnInOrder fun j => Always.of_determined (hpairs j)) _ _
      fun pairs hp => ?_
    apply Vector.ext
    intro l hl
    rw [EthLib.Cryptography.Xmss.getElem_cast_flatMap_halves, Vector.getElem_ofFn]
    have hpl := hp ⟨l / 2, by simp only [V] at *; omega⟩
    simp only [Fin.getElem_fin] at hpl
    rw [hpl]
    rcases Nat.mod_two_eq_zero_or_one l with h2 | h2
    · have e : ∀ h, (⟨2 * (l / 2), h⟩ : Fin V) = ⟨l, hl⟩ := fun h => Fin.ext (by simp only; omega)
      simp only [halfOf, h2, e, ite_true]
    · have e : ∀ h, (⟨2 * (l / 2) + 1, h⟩ : Fin V) = ⟨l, hl⟩ := fun h =>
        Fin.ext (by simp only; omega)
      simp only [halfOf, h2, e]
      rfl
  unfold otsOpenAfter
  refine hstarts.bind ?_
  have hchains : ∀ i : Fin V, Determined w
      (chain H.lanes publicParam .top (topKey b) i 0 x[i].val
        (by have := x[i].isLt; simp only [CHAIN_LENGTH] at *; omega)
        (Vector.ofFn fun l => y l 0)[i]) (y i x[i].val) := fun i => by
    have e : (Vector.ofFn fun l => y l 0)[i] = y i 0 := by simp
    rw [e]
    have h := Settled.chain_of_steps H publicParam (y i) (steps i) 0 x[i].val
      (by have := x[i].isLt; simp only [CHAIN_LENGTH] at *; omega)
    exact Determined.of_settled (by simpa using h)
  refine Determined.of_always (Always.ofFnInOrder (P := fun i v => v = y i x[i].val)
    fun i => Always.of_determined (hchains i)) (fun v => some (randomizer, v)) _ fun v hv => ?_
  have e : v = Vector.ofFn fun l => y l x[l].val :=
    Vector.ext fun l hl => by simpa using hv ⟨l, hl⟩
  rw [e]

/-- For a successful trial on settled rows, the signature's chain values give the top root, so
the dealer's root check passes. -/
theorem determined_layerRoot {w : World hs C} (publicParam : PublicParam) (top : GenTree)
    (b : Fin (2 ^ LAYER_HEIGHT)) (msg : Array UInt64) (randomizer : Randomizer)
    (x : Vector (Fin CHAIN_LENGTH) V) (y : Fin V → ℕ → Digest)
    (steps : ∀ l (k : Fin (CHAIN_LENGTH - 1)),
      Settled w (chainStep H.lanes publicParam .top (topKey b) l k (y l k)) (y l (k.val + 1)))
    (hrow : ∀ l, (top.cpk[b][l]).2.2 = y l 3)
    (test : Settled w ((hashTrials H.lanes (thInput publicParam (.msg .top (topKey b)) msg)).codeword
      randomizer) (some x))
    (leaf : Digest) (pi : Vector Digest LAYER_HEIGHT)
    (hleaf : Settled w (otsLeafHash H.lanes publicParam .top (UInt32.ofNat b.val) (top.ends b.val))
      leaf)
    (hfold : Settled w (fold H.lanes publicParam .top b.val leaf pi) top.root) :
    Determined w (layerRoot H.lanes publicParam .top b.val msg
      ⟨randomizer, Vector.ofFn fun l => y l x[l].val, pi⟩) (some top.root) := by
  simp only [hashTrials, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp] at test
  obtain ⟨lanes, hlanes, hx⟩ := test.bind_inv
  have hx' : codeword? (halfOf 0 lanes) = some x :=
    Settled.unique hx (Settled.of_pure _ _) |>.symm
  have hinput : thInput publicParam (.msg .top (UInt32.ofNat b.val)) (msg ++ randomizer.toArray) =
      thInput publicParam (.msg .top (topKey b)) msg ++ randomizer.toArray := by
    simp only [thInput, Array.append_assoc]
    rfl
  have hends : (Vector.ofFn fun l : Fin V => y l 3) = top.ends b.val := by
    apply Vector.ext
    intro l hl
    simp [GenTree.ends, Nat.mod_eq_of_lt b.isLt, ← hrow ⟨l, hl⟩]
  have hchains : ∀ i : Fin V, Determined w
      (chain H.lanes publicParam .top (UInt32.ofNat b.val) i x[i].val (CHAIN_LENGTH - 1 - x[i].val)
        (by have := x[i].isLt; simp only [CHAIN_LENGTH] at *; omega)
        (Vector.ofFn fun l => y l x[l].val)[i]) (y i 3) := fun i => by
    have e : (Vector.ofFn fun l => y l x[l].val)[i] = y i x[i].val := by simp
    rw [e]
    have h := Settled.chain_of_steps H publicParam (y i) (steps i) x[i].val
      (CHAIN_LENGTH - 1 - x[i].val) (by have := x[i].isLt; simp only [CHAIN_LENGTH] at *; omega)
    have e3 : y i (x[i].val + (CHAIN_LENGTH - 1 - x[i].val)) = y i 3 := by
      have : x[i].val + (CHAIN_LENGTH - 1 - x[i].val) = 3 := by
        have := x[i].isLt; simp only [CHAIN_LENGTH] at *; omega
      rw [this]
    exact Determined.of_settled (e3 ▸ h)
  unfold layerRoot otsLeaf messageDigest th
  simp only [bind_assoc, pure_bind]
  rw [hinput]
  refine (Determined.of_settled hlanes).bind ?_
  simp only [hx', bind_assoc, pure_bind]
  have hends' : Determined w (HashSig.ofFnInOrder V fun i =>
      chain H.lanes publicParam .top (UInt32.ofNat b.val) i x[i].val (CHAIN_LENGTH - 1 - x[i].val)
        (by have := x[i].isLt; simp only [CHAIN_LENGTH] at *; omega)
        (Vector.ofFn fun l => y l x[l].val)[i]) (top.ends b.val) :=
    (Always.ofFnInOrder (P := fun i v => v = y i 3) fun i => Always.of_determined (hchains i)).imp
      (Q := fun v => v = top.ends b.val)
      fun v hv => (Vector.ext fun l hl => by simpa using hv ⟨l, hl⟩).trans hends
  refine hends'.bind ?_
  refine (Determined.of_settled hleaf).bind ?_
  refine (Determined.of_settled hfold).bind ?_
  exact Determined.pure w _

end Open

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing
