module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Pads

/-!
# The stream values of one run

Each stream bit under a hidden key that an operator reads is the value of its stream input in the
cache after the draws.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {ι : Type} [indexDecEq : DecidableEq ι] {hs : OracleSpec ι} [sampleRange : ∀ t, SampleableType (hs.Range t)]
  {C : Committee}

/-! ## Facts on each path of a list of steps -/

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A fact `Q` of each result of a list of steps that stays when the world grows holds for each
result in the last world, on each path. -/
theorem mapM_record {W α γ : Type} [Preorder W] (Q : γ → α → W → Prop)
    (mono : ∀ c x w w', Q c x w → w ≤ w' → Q c x w') :
    ∀ (l : List γ) (X : γ → StateT W ProbComp α),
      (∀ c ∈ l, ∀ w z, z ∈ support ((X c).run w) → Q c z.1 z.2 ∧ w ≤ z.2) →
      ∀ w z, z ∈ support ((l.mapM X).run w) →
        (z.1.length = l.length ∧
          ∀ (k : ℕ) (c : γ), l[k]? = some c → ∃ x, z.1[k]? = some x ∧ Q c x z.2) ∧ w ≤ z.2
  | [], X, _, w, z, h => by
      simp only [List.mapM_nil, StateT.run_pure, support_pure, Set.mem_singleton_iff] at h
      subst h
      exact ⟨⟨rfl, fun k c hc => by simp at hc⟩, le_rfl⟩
  | c :: l, X, step, w, z, h => by
      simp only [List.mapM_cons, StateT.run_bind, support_bind, Set.mem_iUnion, StateT.run_pure,
        support_pure, Set.mem_singleton_iff] at h
      obtain ⟨p, hp, q, hq, rfl⟩ := h
      obtain ⟨hQ, hle⟩ := step c List.mem_cons_self w p hp
      obtain ⟨⟨hlen, hk⟩, hle'⟩ := mapM_record Q mono l X
        (fun c' hc' => step c' (List.mem_cons_of_mem c hc')) p.2 q hq
      refine ⟨⟨by simp [hlen], fun k c' hc' => ?_⟩, hle.trans hle'⟩
      cases k with
      | zero =>
        obtain rfl : c = c' := by simpa using hc'
        exact ⟨p.1, rfl, mono c p.1 p.2 q.2 hQ hle'⟩
      | succ k =>
        obtain ⟨x, hx, hq'⟩ := hk k c' (by simpa using hc')
        exact ⟨x, by simpa using hx, hq'⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A fact `Q` of the result of each operator that stays when the world grows holds for each
operator in the last world, on each path. -/
theorem sequenceFin_record {W α : Type} [Preorder W] :
    ∀ {n : ℕ} (Q : Fin n → α → W → Prop) (_ : ∀ i x w w', Q i x w → w ≤ w' → Q i x w')
      (X : Fin n → StateT W ProbComp α),
      (∀ i w z, z ∈ support ((X i).run w) → Q i z.1 z.2 ∧ w ≤ z.2) →
      ∀ w z, z ∈ support ((OverPermutation.sequenceFin X).run w) →
        (∀ i, Q i (z.1 i) z.2) ∧ w ≤ z.2
  | 0, Q, _, X, _, w, z, h => by
      simp only [OverPermutation.sequenceFin, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at h
      subst h
      exact ⟨fun i => i.elim0, le_rfl⟩
  | n + 1, Q, mono, X, step, w, z, h => by
      simp only [OverPermutation.sequenceFin, StateT.run_bind, support_bind, Set.mem_iUnion,
        StateT.run_pure, support_pure, Set.mem_singleton_iff] at h
      obtain ⟨p, hp, q, hq, rfl⟩ := h
      obtain ⟨hQ, hle⟩ := step 0 w p hp
      obtain ⟨hall, hle'⟩ := sequenceFin_record (fun i : Fin n => Q i.succ)
        (fun i x w w' => mono i.succ x w w') (fun i : Fin n => X i.succ)
        (fun i => step i.succ) p.2 q hq
      refine ⟨fun i => ?_, hle.trans hle'⟩
      cases i using Fin.cases with
      | zero => exact mono 0 p.1 p.2 q.2 hQ hle'
      | succ i => exact hall i

/-! ## The stream values in the cache -/

/-- A cached stream value stays when the world grows. -/
theorem cached_mono
    {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
    {C : Committee} {w w' : World hs C} (h : w ≤ w') {x : StreamInput C} {v : Bit}
    (hx : w.2 x = some v) : w'.2 x = some v :=
  h.2 hx

/-- One stream bit under a hidden key is the value of its stream input in the cache after the
read, on each path. -/
theorem streamBit_record (real : Hash C (OracleComp (unifSpec + hs))) (D : Coalition C)
    (n : KeyName C) (k : Seed) (ρ pos : ℕ) (w : World hs C) (z : Bit × World hs C)
    (h : z ∈ support ((simulateQ worldImpl ((hiddenHash real D).stream n k ρ 0 pos)).run w)) :
    (Hidden D n → z.2.2 (cell n k ρ pos) = some z.1) ∧ w ≤ z.2 := by
  refine ⟨fun hid => ?_, run_support_le _ _ _ h⟩
  have e : (simulateQ worldImpl ((hiddenHash real D).stream n k ρ 0 pos)).run w =
      (fun r => (r.1, (w.1, r.2))) <$>
        ((StreamInput C →ₒ Bit).randomOracle (cell n k ρ pos)).run w.2 := by
    simp [hiddenHash, hid, worldImpl, cell]
  rw [e] at h
  cases hc : w.2 (cell n k ρ pos) with
  | none =>
    rw [QueryImpl.withCaching_run_none _ hc] at h
    simp only [support_map, Set.mem_image] at h
    obtain ⟨r, ⟨u, _, rfl⟩, rfl⟩ := h
    exact QueryCache.cacheQuery_self _ _ _
  | some v =>
    rw [QueryImpl.withCaching_run_some _ hc] at h
    simp only [map_pure, support_pure, Set.mem_singleton_iff] at h
    subst h
    exact hc

/-- The bits of one stream under a hidden key are the values of their stream inputs in the cache
after the reads, on each path. -/
theorem prgBits_record (real : Hash C (OracleComp (unifSpec + hs))) (D : Coalition C)
    (n : KeyName C) (k : Seed) (ρ count : ℕ) (w : World hs C) (z : (ℕ → Bit) × World hs C)
    (h : z ∈ support ((simulateQ worldImpl (prgBits (hiddenHash real D) n k ρ 0 count)).run w)) :
    (Hidden D n → ∀ g < count, z.2.2 (cell n k ρ g) = some (z.1 g)) ∧ w ≤ z.2 := by
  unfold prgBits at h
  simp only [simulateQ_bind, simulateQ_pure, simulateQ_mapM, StateT.run_bind, support_bind,
    Set.mem_iUnion, StateT.run_pure, support_pure, Set.mem_singleton_iff] at h
  obtain ⟨p, hp, rfl⟩ := h
  obtain ⟨⟨hlen, hk⟩, hle⟩ := mapM_record
    (fun (pos : ℕ) (x : Bit) (w' : World hs C) => Hidden D n → w'.2 (cell n k ρ pos) = some x)
    (fun pos x w' w'' hq hw hid => cached_mono hw (hq hid)) (List.range count) _
    (fun pos _ w' z' hz' => streamBit_record real D n k ρ pos w' z' hz') w p hp
  refine ⟨fun hid g hg => ?_, hle⟩
  obtain ⟨x, hx, hq⟩ := hk g g (by simp [hg])
  show p.2.2 (cell n k ρ g) = some (p.1.getD g 0)
  rw [List.getD_eq_getElem?_getD, hx]
  exact hq hid

section Draws

variable {E P : Type} [fieldE : Field E] [bitAlgebra : Algebra Bit E]

/-- The stream values of the held hidden terms in the PRSS draws of one operator are the values of
their stream inputs in the cache after the draws, on each path. -/
theorem rerandDraws_record
    {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
    {C : Committee} {E : Type} [Field E] [Algebra Bit E] (real : Hash C (OracleComp (unifSpec + hs))) (D : Coalition C)
    {param : PublicParam} (seeds : C.Term → Seed) (pair : C.Pair → Seed) (i : C.Party) (ρ count : ℕ) (w : World hs C)
    (z : PrssOutput C Bit × World hs C)
    (h : z ∈ support ((simulateQ worldImpl (rerandDraws (E := E) (hiddenHash real D)
      (contextOf i (keysOn param seeds pair i)) ρ count)).run w)) :
    (∀ T, i ∈ C.holders T → Hidden D (.term T) → ∀ g < count,
      z.2.2 (cell (.term T) (seeds T) ρ g) = some (z.1.1 T g)) ∧ w ≤ z.2 := by
  unfold rerandDraws at h
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, support_bind, Set.mem_iUnion,
    StateT.run_pure, support_pure, Set.mem_singleton_iff] at h
  obtain ⟨p, hp, q, hq, rfl⟩ := h
  rw [simulateQ_mapM] at hp
  obtain ⟨⟨_, hk⟩, hle⟩ := mapM_record
    (fun (T : C.Term) (f : ℕ → Bit) (w' : World hs C) => i ∈ C.holders T → Hidden D (.term T) →
      ∀ g < count, w'.2 (cell (.term T) (seeds T) ρ g) = some (f g))
    (fun T f w' w'' hq hw hT hid g hg => cached_mono hw (hq hT hid g hg)) C.terms _
    (fun T _ w' z' hz' => by
      by_cases hT : i ∈ C.holders T
      · have key : (contextOf i (keysOn param seeds pair i)).prss.term T = seeds T := by
          simp [contextOf, prssOf, keysOn, hT]
        have held : (contextOf i (keysOn param seeds pair i)).self ∈ C.holders T := hT
        rw [ite_eq_left held, key] at hz'
        obtain ⟨h1, h2⟩ := prgBits_record real D (.term T) (seeds T) ρ count w' z' hz'
        exact ⟨fun _ hid => h1 hid, h2⟩
      · have lacks : (contextOf i (keysOn param seeds pair i)).self ∉ C.holders T := hT
        rw [ite_eq_right lacks] at hz'
        simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz'
        subst hz'
        exact ⟨fun held => absurd held hT, le_rfl⟩) w p hp
  have hle' := run_support_le _ _ _ hq
  refine ⟨fun T hT hid g hg => ?_, hle.trans hle'⟩
  obtain ⟨x, hx, hq'⟩ := hk (C.terms.idxOf T) T
    (List.getElem?_idxOf (ThresholdLeanXmss.Dkg.mem_terms T))
  show q.2.2 _ = some ((p.1.getD (C.terms.idxOf T) fun _ => 0) g)
  rw [List.getD_eq_getElem?_getD, hx]
  exact cached_mono hle' (hq' hT hid g hg)

/-- The stream values of the held hidden terms in the PRSS draws of all operators are the values
of their stream inputs in the cache after the draws, on each path. So the holders of one hidden
term have the same stream values in one run. -/
theorem rerandLocals_record (real : Hash C (OracleComp (unifSpec + hs))) (K : Constants C E)
    (D : Coalition C) {param : PublicParam} (seeds : C.Term → Seed) (pair : C.Pair → Seed) (ρ count : ℕ)
    (st : C.Party → Option (ExecState C P))
    (hsched : ∀ i x, st i = some x →
      x.ctx = contextOf i (keysOn param seeds pair i) ∧ x.run.label = ρ ∧ x.pending.2 = count)
    (w : World hs C) (z : (C.Party → Option (PrssOutput C Bit)) × World hs C)
    (h : z ∈ support ((rerandLocals (E := E) real K D st).run w)) :
    (∀ i rz, z.1 i = some rz → ∀ T, i ∈ C.holders T → Hidden D (.term T) → ∀ g < count,
      z.2.2 (cell (.term T) (seeds T) ρ g) = some (rz.1 T g)) ∧ w ≤ z.2 := by
  unfold rerandLocals at h
  refine sequenceFin_record
    (fun (i : C.Party) (o : Option (PrssOutput C Bit)) (w' : World hs C) =>
      ∀ rz, o = some rz → ∀ T, i ∈ C.holders T → Hidden D (.term T) → ∀ g < count,
        w'.2 (cell (.term T) (seeds T) ρ g) = some (rz.1 T g))
    (fun i o w' w'' hq hw rz ho T hT hid g hg => cached_mono hw (hq rz ho T hT hid g hg)) _
    (fun i w' z' hz' => ?_) w z h
  unfold roundLocal cutRound at hz'
  by_cases hi : i ∈ D.1
  · simp only [hi, ite_true, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz'
    subst hz'
    exact ⟨fun rz ho => (by cases ho), le_rfl⟩
  · simp only [hi, ite_false] at hz'
    cases hx : st i with
    | none =>
      simp only [hx, Option.map_none, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hz'
      subst hz'
      exact ⟨fun rz ho => (by cases ho), le_rfl⟩
    | some x =>
      obtain ⟨c1, c2, c3⟩ := hsched i x hx
      simp only [hx, Option.map_some, worldRoles, StateT.run_map, support_map, Set.mem_image,
        c1, c2, c3] at hz'
      obtain ⟨r, hr, rfl⟩ := hz'
      obtain ⟨h1, h2⟩ := rerandDraws_record (E := E) real D seeds pair i ρ count w' r hr
      refine ⟨fun rz ho => ?_, h2⟩
      obtain rfl : r.1 = rz := Option.some.inj ho
      exact h1

end Draws

end ThresholdLeanXmss.Mpc
