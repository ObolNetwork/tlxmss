module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Record

/-!
# Agreement of repeated stream draws

When stream calls settle, each operator can replay its bits from the cache after the draws.
Holders of the same term therefore agree.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
  {C : Committee}

variable (hs) (C) in
/-- **Settling streams**. After a stream call, repeating it returns the cached bit and preserves
the world. -/
def StreamsSettle (real : Hash C (OracleComp (unifSpec + hs))) : Prop :=
  ∀ name key ρ idx position (w : World hs C) z,
    z ∈ support ((simulateQ worldImpl
      (liftStreams (C := C) (real.stream name key ρ idx position))).run w) →
    Settled z.2 (liftStreams (C := C) (real.stream name key ρ idx position)) z.1

/-- One stream bit is read again with the same value in the world after the read. -/
private theorem streamBit_settled (real : Hash C (OracleComp (unifSpec + hs)))
    (streams : StreamsSettle hs C real) (D : Coalition C) (n : KeyName C) (k : Seed) (ρ pos : ℕ)
    (w : World hs C) (z : Bit × World hs C)
    (h : z ∈ support ((simulateQ worldImpl ((hiddenHash real D).stream n k ρ 0 pos)).run w)) :
    Settled z.2 ((hiddenHash real D).stream n k ρ 0 pos) z.1 ∧ w ≤ z.2 := by
  refine ⟨?_, run_support_le _ _ _ h⟩
  by_cases hid : Hidden D n
  · have hc := (streamBit_record real D n k ρ pos w z h).1 hid
    have e : (simulateQ worldImpl ((hiddenHash real D).stream n k ρ 0 pos)).run z.2 =
        (fun r => (r.1, (z.2.1, r.2))) <$>
          ((StreamInput C →ₒ Bit).randomOracle (cell n k ρ pos)).run z.2.2 := by
      simp [hiddenHash, hid, worldImpl, cell]
    unfold Settled
    rw [e, QueryImpl.withCaching_run_some _ hc, map_pure]
  · have e : (hiddenHash real D).stream n k ρ 0 pos = liftStreams (real.stream n k ρ 0 pos) := by
      simp [hiddenHash, hid]
    rw [e] at h ⊢
    exact streams n k ρ 0 pos w z h

/-- Each bit of one stream below the count is read again with the same value in the world after
the reads. -/
private theorem prgBits_settled (real : Hash C (OracleComp (unifSpec + hs)))
    (streams : StreamsSettle hs C real) (D : Coalition C) (n : KeyName C) (k : Seed)
    (ρ count : ℕ) (w : World hs C) (z : (ℕ → Bit) × World hs C)
    (h : z ∈ support ((simulateQ worldImpl (prgBits (hiddenHash real D) n k ρ 0 count)).run w)) :
    (∀ g < count, Settled z.2 ((hiddenHash real D).stream n k ρ 0 g) (z.1 g)) ∧ w ≤ z.2 := by
  unfold prgBits at h
  simp only [simulateQ_bind, simulateQ_pure, simulateQ_mapM, StateT.run_bind, support_bind,
    Set.mem_iUnion, StateT.run_pure, support_pure, Set.mem_singleton_iff] at h
  obtain ⟨p, hp, rfl⟩ := h
  obtain ⟨⟨_, hk⟩, hle⟩ := mapM_record
    (fun (pos : ℕ) (x : Bit) (w' : World hs C) =>
      Settled w' ((hiddenHash real D).stream n k ρ 0 pos) x)
    (fun pos x w' w'' hq hw => Settled.mono hq hw) (List.range count) _
    (fun pos _ w' z' hz' => streamBit_settled real streams D n k ρ pos w' z' hz') w p hp
  refine ⟨fun g hg => ?_, hle⟩
  obtain ⟨x, hx, hq⟩ := hk g g (by simp [hg])
  show Settled p.2 _ (p.1.getD g 0)
  rw [List.getD_eq_getElem?_getD, hx]
  exact hq

section Draws

variable {E P : Type} [fieldE : Field E] [bitAlgebra : Algebra Bit E]

omit [Field E] [Algebra Bit E] in
/-- The PRSS values of each held term below the count in the draws of one operator are read again
with the same values in the world after the draws. -/
private theorem rerandDraws_settled (real : Hash C (OracleComp (unifSpec + hs)))
    (streams : StreamsSettle hs C real) (D : Coalition C) {param : PublicParam} (seeds : C.Term → Seed)
    (pair : C.Pair → Seed) (i : C.Party) (ρ count : ℕ) (w : World hs C)
    (z : PrssOutput C Bit × World hs C)
    (h : z ∈ support ((simulateQ worldImpl (rerandDraws (E := E) (hiddenHash real D)
      (contextOf i (keysOn param seeds pair i)) ρ count)).run w)) :
    (∀ T, i ∈ C.holders T → ∀ g < count,
      Settled z.2 ((hiddenHash real D).stream (.term T) (seeds T) ρ 0 g) (z.1.1 T g)) ∧
      w ≤ z.2 := by
  unfold rerandDraws at h
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, support_bind, Set.mem_iUnion,
    StateT.run_pure, support_pure, Set.mem_singleton_iff] at h
  obtain ⟨p, hp, q, hq, rfl⟩ := h
  rw [simulateQ_mapM] at hp
  obtain ⟨⟨_, hk⟩, hle⟩ := mapM_record
    (fun (T : C.Term) (f : ℕ → Bit) (w' : World hs C) => i ∈ C.holders T → ∀ g < count,
      Settled w' ((hiddenHash real D).stream (.term T) (seeds T) ρ 0 g) (f g))
    (fun T f w' w'' hq hw hT g hg => Settled.mono (hq hT g hg) hw) C.terms _
    (fun T _ w' z' hz' => by
      by_cases hT : i ∈ C.holders T
      · have key : (contextOf i (keysOn param seeds pair i)).prss.term T = seeds T := by
          simp [contextOf, prssOf, keysOn, hT]
        have held : (contextOf i (keysOn param seeds pair i)).self ∈ C.holders T := hT
        rw [ite_eq_left held, key] at hz'
        obtain ⟨h1, h2⟩ := prgBits_settled real streams D (.term T) (seeds T) ρ count w' z' hz'
        exact ⟨fun _ => h1, h2⟩
      · have lacks : (contextOf i (keysOn param seeds pair i)).self ∉ C.holders T := hT
        rw [ite_eq_right lacks] at hz'
        simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz'
        subst hz'
        exact ⟨fun held => absurd held hT, le_rfl⟩) w p hp
  have hle' := run_support_le _ _ _ hq
  refine ⟨fun T hT g hg => ?_, hle.trans hle'⟩
  obtain ⟨x, hx, hq'⟩ := hk (C.terms.idxOf T) T
    (List.getElem?_idxOf (ThresholdLeanXmss.Dkg.mem_terms T))
  show Settled q.2 _ ((p.1.getD (C.terms.idxOf T) fun _ => 0) g)
  rw [List.getD_eq_getElem?_getD, hx]
  exact Settled.mono (hq' hT g hg) hle'

/-- The PRSS draws of all honest operators with the count `cnt`, as in `rerand` and in `and`. Two
holders of one term have the same values of the term below the count, on each path. -/
theorem drawLocals_agree
    {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
    {C : Committee} {E : Type} {P : Type} [Field E] [Algebra Bit E] (real : Hash C (OracleComp (unifSpec + hs)))
    (streams : StreamsSettle hs C real) (D : Coalition C) {param : PublicParam} (seeds : C.Term → Seed)
    (pair : C.Pair → Seed) (ρ count : ℕ) (cnt : ExecState C P → ℕ)
    (st : C.Party → Option (ExecState C P))
    (hsched : ∀ i x, st i = some x →
      x.ctx = contextOf i (keysOn param seeds pair i) ∧ x.run.label = ρ ∧ cnt x = count)
    (w : World hs C) (z : (C.Party → Option (PrssOutput C Bit)) × World hs C)
    (h : z ∈ support ((OverPermutation.sequenceFin (roundLocal worldRoles D
      (fun i => (st i).map fun s =>
        rerandDraws (E := E) (hiddenHash real D) s.ctx s.run.label (cnt s)))).run w)) :
    ∀ i j rz rz', z.1 i = some rz → z.1 j = some rz' → ∀ T, i ∈ C.holders T →
      j ∈ C.holders T → ∀ g < count, rz.1 T g = rz'.1 T g := by
  suffices hall : ∀ i rz, z.1 i = some rz → ∀ T, i ∈ C.holders T → ∀ g < count,
      Settled z.2 ((hiddenHash real D).stream (.term T) (seeds T) ρ 0 g) (rz.1 T g) by
    intro i j rz rz' hi hj T hiT hjT g hg
    exact Settled.unique (hall i rz hi T hiT g hg) (hall j rz' hj T hjT g hg)
  refine (sequenceFin_record
    (fun (i : C.Party) (o : Option (PrssOutput C Bit)) (w' : World hs C) =>
      ∀ rz, o = some rz → ∀ T, i ∈ C.holders T → ∀ g < count,
        Settled w' ((hiddenHash real D).stream (.term T) (seeds T) ρ 0 g) (rz.1 T g))
    (fun i o w' w'' hq hw rz ho T hT g hg => Settled.mono (hq rz ho T hT g hg) hw) _
    (fun i w' z' hz' => ?_) w z h).1
  unfold roundLocal at hz'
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
      obtain ⟨h1, h2⟩ := rerandDraws_settled (E := E) real streams D seeds pair i ρ count w' r hr
      refine ⟨fun rz ho => ?_, h2⟩
      obtain rfl : r.1 = rz := Option.some.inj ho
      exact h1

/-- The draws of `rerand` give the premise `draws` of `recordedCopies_rerand`. -/
theorem rerandLocals_agree (real : Hash C (OracleComp (unifSpec + hs)))
    (streams : StreamsSettle hs C real) (K : Constants C E) (D : Coalition C)
    {param : PublicParam} (seeds : C.Term → Seed) (pair : C.Pair → Seed) (ρ count : ℕ)
    (st : C.Party → Option (ExecState C P))
    (hsched : ∀ i x, st i = some x →
      x.ctx = contextOf i (keysOn param seeds pair i) ∧ x.run.label = ρ ∧ x.pending.2 = count)
    (w : World hs C) (z : (C.Party → Option (PrssOutput C Bit)) × World hs C)
    (h : z ∈ support ((rerandLocals (E := E) real K D st).run w)) :
    ∀ i j rz rz', z.1 i = some rz → z.1 j = some rz' → ∀ T, i ∈ C.holders T →
      j ∈ C.holders T → T ∉ filledTerms K → ∀ g < count, rz.1 T g = rz'.1 T g :=
  fun i j rz rz' hi hj T hiT hjT _ =>
    drawLocals_agree (E := E) real streams D seeds pair ρ count (fun s => s.pending.2) st
      hsched w z h i j rz rz' hi hj T hiT hjT

end Draws

end ThresholdLeanXmss.Mpc
