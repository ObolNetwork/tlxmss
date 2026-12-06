module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.CheckCoinPad

/-!
# The holders of a hidden term agree at the first coin

Each element of a hidden term that an operator draws at the first coin has the bits of its stream
inputs in the cache after the draws.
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

/-- One stream bit under a hidden key at the index `idx` is the value of its stream input in the
cache after the read, on each path. -/
private theorem streamBit_record_at (real : Hash C (OracleComp (unifSpec + hs))) (D : Coalition C)
    (n : KeyName C) (k : Seed) (ρ idx pos : ℕ) (w : World hs C) (z : Bit × World hs C)
    (h : z ∈ support ((simulateQ worldImpl ((hiddenHash real D).stream n k ρ idx pos)).run w)) :
    (Hidden D n → z.2.2 (cell n k ρ pos idx) = some z.1) ∧ w ≤ z.2 := by
  refine ⟨fun hid => ?_, run_support_le _ _ _ h⟩
  have e : (simulateQ worldImpl ((hiddenHash real D).stream n k ρ idx pos)).run w =
      (fun r => (r.1, (w.1, r.2))) <$>
        ((StreamInput C →ₒ Bit).randomOracle (cell n k ρ pos idx)).run w.2 := by
    simp [hiddenHash, hid, worldImpl, cell]
  rw [e] at h
  cases hc : w.2 (cell n k ρ pos idx) with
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

/-- The bits of one stream under a hidden key at the index `idx` are the values of their stream
inputs in the cache after the reads, on each path. -/
private theorem prgBits_record_at (real : Hash C (OracleComp (unifSpec + hs))) (D : Coalition C)
    (n : KeyName C) (k : Seed) (ρ idx count : ℕ) (w : World hs C) (z : (ℕ → Bit) × World hs C)
    (h : z ∈ support ((simulateQ worldImpl (prgBits (hiddenHash real D) n k ρ idx count)).run w)) :
    (Hidden D n → ∀ g < count, z.2.2 (cell n k ρ g idx) = some (z.1 g)) ∧ w ≤ z.2 := by
  unfold prgBits at h
  simp only [simulateQ_bind, simulateQ_pure, simulateQ_mapM, StateT.run_bind, support_bind,
    Set.mem_iUnion, StateT.run_pure, support_pure, Set.mem_singleton_iff] at h
  obtain ⟨p, hp, rfl⟩ := h
  obtain ⟨⟨_, hk⟩, hle⟩ := mapM_record
    (fun (pos : ℕ) (x : Bit) (w' : World hs C) => Hidden D n → w'.2 (cell n k ρ pos idx) = some x)
    (fun pos x w' w'' hq hw hid => cached_mono hw (hq hid)) (List.range count) _
    (fun pos _ w' z' hz' => streamBit_record_at real D n k ρ idx pos w' z' hz') w p hp
  refine ⟨fun hid g hg => ?_, hle⟩
  obtain ⟨x, hx, hq⟩ := hk g g (by simp [hg])
  show p.2.2 (cell n k ρ g idx) = some (p.1.getD g 0)
  rw [List.getD_eq_getElem?_getD, hx]
  exact hq hid

section Draws

variable {E P : Type} [Field E] [Algebra Bit E]

/-- The bits of each element of one stream under a hidden key are the values of their stream
inputs in the cache after the draw, on each path. -/
private theorem elementDraw_record (real : Hash C (OracleComp (unifSpec + hs))) (K : Constants C E)
    (D : Coalition C) (n : KeyName C) (k : Seed) (ρ idx count : ℕ) (w : World hs C)
    (z : (ℕ → E) × World hs C)
    (h : z ∈ support ((simulateQ worldImpl
      ((elementCodec (hiddenHash real D) K).draw n k ρ idx count)).run w)) :
    (Hidden D n → ∀ g < count, ∀ b : Fin elementBits,
      z.2.2 (cell n k ρ (elementBits * g + b) idx) = some (K.encode (z.1 g) b)) ∧ w ≤ z.2 := by
  simp only [elementCodec, simulateQ_bind, simulateQ_pure, StateT.run_bind, support_bind,
    Set.mem_iUnion, StateT.run_pure, support_pure, Set.mem_singleton_iff] at h
  obtain ⟨p, hp, rfl⟩ := h
  obtain ⟨h1, h2⟩ := prgBits_record_at real D n k ρ idx (elementBits * count) w p hp
  refine ⟨fun hid g hg b => ?_, h2⟩
  simp only [Equiv.apply_symm_apply]
  refine h1 hid _ ?_
  have hb := b.2
  calc elementBits * g + b < elementBits * g + elementBits := by omega
    _ = elementBits * (g + 1) := by ring
    _ ≤ elementBits * count := Nat.mul_le_mul_left _ hg

/-- The bits of the elements of the held hidden terms in the draws of the check of one operator
are the values of their stream inputs in the cache after the draws, on each path. -/
theorem checkDraws_record (real : Hash C (OracleComp (unifSpec + hs))) (K : Constants C E)
    (D : Coalition C) {param : PublicParam} (seeds : C.Term → Seed) (pair : C.Pair → Seed) (i : C.Party)
    (idx count ρ : ℕ) (w : World hs C) (z : PrssOutput C E × World hs C)
    (h : z ∈ support ((simulateQ worldImpl (checkDraws (hiddenHash real D) K
      (contextOf i (keysOn param seeds pair i)) idx count ρ)).run w)) :
    (∀ T, i ∈ C.holders T → Hidden D (.term T) → ∀ g < count, ∀ b : Fin elementBits,
      z.2.2 (cell (.term T) (seeds T) ρ (elementBits * g + b) idx) =
        some (K.encode (z.1.1 T g) b)) ∧ w ≤ z.2 := by
  unfold checkDraws at h
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, support_bind, Set.mem_iUnion,
    StateT.run_pure, support_pure, Set.mem_singleton_iff] at h
  obtain ⟨p, hp, q, hq, rfl⟩ := h
  rw [simulateQ_mapM] at hp
  obtain ⟨⟨_, hk⟩, hle⟩ := mapM_record
    (fun (T : C.Term) (f : ℕ → E) (w' : World hs C) => i ∈ C.holders T → Hidden D (.term T) →
      ∀ g < count, ∀ b : Fin elementBits,
        w'.2 (cell (.term T) (seeds T) ρ (elementBits * g + b) idx) = some (K.encode (f g) b))
    (fun T f w' w'' hq hw hT hid g hg b => cached_mono hw (hq hT hid g hg b)) C.terms _
    (fun T _ w' z' hz' => by
      by_cases hT : i ∈ C.holders T
      · have key : (contextOf i (keysOn param seeds pair i)).prss.term T = seeds T := by
          simp [contextOf, prssOf, keysOn, hT]
        have held : (contextOf i (keysOn param seeds pair i)).self ∈ C.holders T := hT
        rw [ite_eq_left held, key] at hz'
        obtain ⟨h1, h2⟩ := elementDraw_record real K D (.term T) (seeds T) ρ idx count w' z' hz'
        exact ⟨fun _ hid => h1 hid, h2⟩
      · have lacks : (contextOf i (keysOn param seeds pair i)).self ∉ C.holders T := hT
        rw [ite_eq_right lacks] at hz'
        simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz'
        subst hz'
        exact ⟨fun held => absurd held hT, le_rfl⟩) w p hp
  have hle' := run_support_le _ _ _ hq
  refine ⟨fun T hT hid g hg b => ?_, hle.trans hle'⟩
  obtain ⟨x, hx, hq'⟩ := hk (C.terms.idxOf T) T
    (List.getElem?_idxOf (ThresholdLeanXmss.Dkg.mem_terms T))
  show q.2.2 _ = some (K.encode ((p.1.getD (C.terms.idxOf T) fun _ => 0) g) b)
  rw [List.getD_eq_getElem?_getD, hx]
  exact cached_mono hle' (hq' hT hid g hg b)

/-- The honest holders of a hidden term draw the same elements at the first coin, because they read
the same stream inputs. -/
theorem firstHoldersAgree (real : Hash C (OracleComp (unifSpec + hs))) (K : Constants C E) :
    FirstHoldersAgree K real P := by
  intro R proper s pre path hsym hst σ cL cR rel live x hx T hid i j ri rj hi hj hri hrj hiT hjT g hg
  have hall := (sequenceFin_record
    (fun (l : C.Party) (o : Option (PrssOutput C E)) (w' : World hs C) =>
      ∀ rz, o = some rz → ∀ T, l ∈ C.holders T → Hidden R.D (.term T) →
        ∀ g < (coins s.tupleBits + Nat.clog 2 (viewBitsOf s.tupleBits)), ∀ b : Fin elementBits,
          w'.2 (cell (.term T) (R.emuSeeds T) (R.label pre) (elementBits * g + b) 1) =
            some (K.encode (rz.1 T g) b))
    (fun l o w' w'' hq hw rz ho T hT hid g hg b => cached_mono hw (hq rz ho T hT hid g hg b)) _
    (fun l w' z' hz' => ?_) cR.2 x hx).1
  · refine K.encode.injective (funext fun b => Option.some.inj ?_)
    rw [← hall i ri hri T hiT hid g hg b, hall j rj hrj T hjT hid g hg b]
  · unfold roundLocal cutRound at hz'
    by_cases hl : l ∈ R.D.1
    · simp only [hl, ite_true, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz'
      subst hz'
      exact ⟨fun rz ho => (by cases ho), le_rfl⟩
    · simp only [hl, ite_false] at hz'
      cases ha : cR.1.2 l with
      | none =>
        simp only [ha, Option.map_none, StateT.run_pure, support_pure,
          Set.mem_singleton_iff] at hz'
        subst hz'
        exact ⟨fun rz ho => (by cases ho), le_rfl⟩
      | some a =>
        have sb := rel.scheduleR l a ha
        simp only [ha, Option.map_some, worldRoles, StateT.run_map, support_map, Set.mem_image,
          firstLoc, sb.1, sb.2.2.2.2.2.2.2.1] at hz'
        obtain ⟨r, hr, rfl⟩ := hz'
        obtain ⟨h1, h2⟩ := checkDraws_record real K R.D R.emuSeeds R.emuPairs l 1
          ((coins s.tupleBits + Nat.clog 2 (viewBitsOf s.tupleBits))) (R.label pre) w' r hr
        refine ⟨fun rz ho => ?_, h2⟩
        obtain rfl : r.1 = rz := Option.some.inj ho
        exact h1

/-- `FirstBound`, for a field with more than two elements. -/
theorem firstBound_of_card [Fintype E] [SampleableType E] (hE : 2 < Fintype.card E)
    (real : Hash C (OracleComp (unifSpec + hs))) (K : Constants C E) : FirstBound K real P :=
  firstBound_of_uniform K hE real (firstCoinUniform_of_padCoupling K real
    (firstPadCoupling_of_agree K real (firstHoldersAgree real K)))

end Draws

end ThresholdLeanXmss.Mpc
