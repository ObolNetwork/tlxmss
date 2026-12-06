module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Simulation.Hybrid
public import ThresholdLeanXmssDkg.Proofs.TopSigning.Rounds.Hit
public import ThresholdLeanXmssDkg.Proofs.Mpc.HiddenKeys.KeyHitHash
public import ThresholdLeanXmssDkg.Proofs.Mpc.HiddenKeys.KeyBadFresh

/-!
# The hybrid of the hidden keys in the top session game

The hidden calls of Game 4 are the PRF cells and the mask cells under the keys of the hidden names
(`topEnc`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open EthLib.Base (listEquivByteArray)
open OracleComp OracleSpec ENNReal
open EthLib.Cryptography.SufCma (runIn)

attribute [local instance] Classical.propDecidable

variable {C : Committee}

/-- **A hidden top call** identifies a hidden key and a PRF or mask cell under that key. -/
abbrev TopX (C : Committee) (D : Coalition C) := {n : KeyName C // Hidden D n} × KeyCell C

variable (D : Coalition C)

/-- The input of a hidden call under the private values `v`. -/
def topEnc (v : SeedPriv C) (x : TopX C D) : HashInput :=
  keyCell (privVal v x.1.1) x.2

/-- The values of the seeds and of the pair keys that are not hidden, under the private values
`w`. -/
def openValues (w : SeedPriv C) : Set Seed :=
  {k | ∃ n, n ≠ .parameter ∧ ¬ Hidden D n ∧ privVal w n = k}

/-- **Good private values** assign distinct keys to hidden names and separate them from the open
keys. -/
def TopGood (w v : SeedPriv C) : Prop :=
  (∀ n n', Hidden D n → Hidden D n' → privVal v n = privVal v n' → n = n') ∧
    ∀ n, Hidden D n → privVal v n ∉ openValues D w

/-- The ideal world logs calls at cells whose keys lie outside the open values. -/
def topDset (w : SeedPriv C) : Set HashInput :=
  {t | ∃ (k : Seed) (q : KeyCell C), k ∉ openValues D w ∧ t = keyCell k q}

/-- The hybrid charges byte queries in `topDset`. -/
def TopCharged (w : SeedPriv C) : (DeriveSpec (TopX C D)).Domain → Prop
  | .inl (.inr t) => t ∈ topDset D w
  | _ => False

variable {D}

/-- With distinct hidden keys and an encodable quorum, distinct hidden cells have distinct byte
inputs. -/
theorem topEnc_injective (hn : C.n ≤ 32) {w v : SeedPriv C} (h : TopGood D w v) :
    Function.Injective (topEnc D v) := by
  intro x y e
  obtain ⟨hk, hq⟩ := (cellTags_keyCell hn).inj _ _ _ _ e
  exact Prod.ext (Subtype.ext (h.1 _ _ x.1.2 y.1.2 hk)) hq

/-- Every encoded cell under a good hidden key belongs to the charged set. -/
theorem topEnc_mem {w v : SeedPriv C} (h : TopGood D w v) (x : TopX C D) :
    topEnc D v x ∈ topDset D w :=
  ⟨privVal v x.1.1, x.2, h.2 _ x.1.2, rfl⟩

/-- The initial fixed table contains no answer for an encoded hidden cell. -/
theorem baseCache_topEnc (Th : HashInput → HashOutput) (v : SeedPriv C) (x : TopX C D) :
    baseCache Th (topEnc D v x) = none := by
  rcases x with ⟨n, (y | ⟨y, message, J⟩)⟩
  · exact baseCache_prfInput Th _ y
  · exact baseCache_maskInput Th _ y message J

/-- For good private values, the chance that a fixed input encodes a hidden cell is at most one
uniform seed guess per hidden name. -/
private theorem prEvent_topEnc_le (hn : C.n ≤ 32) (w : SeedPriv C) (t : HashInput) :
    Pr{let v ← samplePriv (C := C)}[TopGood D w v ∧ ∃ x, topEnc D v x = t] ≤
      ((hiddenNames (C := C)).length : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  by_cases ht : ∃ k q, keyCell (C := C) k q = t
  · obtain ⟨k, q, hkq⟩ := ht
    calc Pr{let v ← samplePriv (C := C)}[TopGood D w v ∧ ∃ x, topEnc D v x = t]
        ≤ Pr{let v ← samplePriv (C := C)}[∃ a ∈ hiddenNames (C := C), privVal v a ∈ ({k} : Finset Seed)] := by
          refine prEvent_mono _ _ _ fun v ⟨_, x, hx⟩ => ⟨x.1.1, mem_hiddenNames_of_hidden x.1.2, ?_⟩
          rw [Finset.mem_singleton]
          exact ((cellTags_keyCell hn).inj _ _ _ _ (hx.trans hkq.symm)).1
      _ ≤ _ := by
          refine (prEvent_privVal_mem_le {k}).trans_eq ?_
          rw [Finset.card_singleton, Nat.cast_one, mul_one]
  · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun v _ ⟨_, x, hx⟩ => ht ⟨_, _, hx⟩]
    exact zero_le

variable (D) in
/-- The private values of the dealer from the values `w` of the open names and the values `v` of
the hidden names. -/
def mergePriv (w v : SeedPriv C) : SeedPriv C :=
  ⟨w.commit, fun T => if Hidden D (.term T) then v.term T else w.term T,
    fun p => if Hidden D (.pair p) then v.pair p else w.pair p⟩

/-- Merged private values with no key collision are good. -/
theorem topGood_of_not_keyCollision {w v : SeedPriv C} (publicParam : PublicParam) (top : Tsig.TopTree)
    (h : ¬ KeyCollision (C := C) ⟨publicParam, (mergePriv D w v).term, (mergePriv D w v).pair, top⟩) :
    TopGood D w v := by
  set m := mergePriv D w v
  have hnodup : ((hiddenNames (C := C)).map (privVal m)).Nodup := by
    have e : (hiddenNames (C := C)).map (privVal m) =
        C.terms.map m.term ++ (Finset.univ : Finset C.Pair).toList.map m.pair := by
      simp only [hiddenNames, List.map_append, List.map_map]
      rfl
    rw [e]
    simpa [KeyCollision] using h
  have hmem : ∀ n : KeyName C, n ≠ .parameter → n ∈ hiddenNames (C := C) := by
    rintro (_ | T | p) hn
    · exact (hn rfl).elim
    · exact List.mem_append_left _ (List.mem_map.2 ⟨T, by simp [Committee.terms], rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.2 ⟨p, by simp, rfl⟩)
  have hinj : ∀ n n' : KeyName C, n ≠ .parameter → n' ≠ .parameter →
      privVal m n = privVal m n' → n = n' := fun n n' hn hn' e =>
    List.inj_on_of_nodup_map hnodup (hmem n hn) (hmem n' hn') e
  have hhid : ∀ n, Hidden D n → privVal m n = privVal v n := by
    rintro (_ | T | p) hn
    · exact hn.elim
    · simp only [privVal, m, mergePriv, hn, ↓reduceIte]
    · simp only [privVal, m, mergePriv, hn, ↓reduceIte]
  have hopen : ∀ n, n ≠ .parameter → ¬ Hidden D n → privVal m n = privVal w n := by
    rintro (_ | T | p) hn hh
    · exact (hn rfl).elim
    · simp only [privVal, m, mergePriv, hh, ↓reduceIte]
    · simp only [privVal, m, mergePriv, hh, ↓reduceIte]
  have hpar : ∀ n, Hidden D n → n ≠ .parameter := by
    rintro (_ | T | p) hn
    · exact hn.elim
    · exact fun e => by cases e
    · exact fun e => by cases e
  refine ⟨fun n n' hn hn' e => hinj n n' (hpar n hn) (hpar n' hn') ?_, fun n hn ho => ?_⟩
  · rw [hhid n hn, hhid n' hn', e]
  · obtain ⟨n', hn'p, hn'h, e⟩ := ho
    have := hinj n' n hn'p (hpar n hn) (by rw [hopen n' hn'p hn'h, hhid n hn, e])
    exact hn'h (this ▸ hn)

/-- An involution of two independent uniform draws keeps the law of its first entry. -/
theorem prEvent_uniformSample_fst_of_involutive {γ : Type} [SampleableType γ]
    (σ : γ × γ → γ × γ) (hσ : Function.Involutive σ) (p : γ → Prop) :
    Pr{let x ← $ᵗ γ; let y ← $ᵗ γ}[p (σ (x, y)).1] = Pr{let x ← $ᵗ γ}[p x] := by
  have hb : Function.Bijective (Function.uncurry fun x y => σ (x, y)) := by
    have e : (Function.uncurry fun x y => σ (x, y)) = σ := funext fun _ => rfl
    rw [e]
    exact hσ.bijective
  rw [SampleableType.prEvent_uniformSample_pair_of_bijective hb (fun z => p z.1),
    SampleableType.prEvent_uniformSample_prod]
  have h : (do let x ← $ᵗ γ; let _ ← $ᵗ γ; pure (p x) : ProbComp Prop) =ᵈ
      (do let x ← $ᵗ γ; pure (p x)) :=
    EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_const _ _
  simpa only [prEvent_norm, id_map', id_eq] using h.prEvent_eq id

/-- The raw draws of the private values. -/
private abbrev PrivBits (C : Committee) :=
  (C.Party → C.Party → BitVec 256) × (C.Term → BitVec 256) × (C.Pair → BitVec 256)

/-- The private values of the raw draws. -/
private def privOfBits (z : PrivBits C) : SeedPriv C :=
  ⟨fun i j => Tsig.lanes4 (z.1 i j), fun T => Tsig.lanes4 (z.2.1 T), fun p => Tsig.lanes4 (z.2.2 p)⟩

/-- Sampling a uniform pair gives the law of two independent uniform draws. -/
theorem uniformSample_prod_evalDistEq {α β : Type} [SampleableType α] [SampleableType β] :
    ($ᵗ (α × β) : ProbComp (α × β)) =ᵈ (do let a ← $ᵗ α; let b ← $ᵗ β; pure (a, b)) :=
  EvalDistEq.of_forall_prEvent_eq fun p => by
    simpa only [prEvent_norm] using SampleableType.prEvent_uniformSample_prod p

/-- The private values have the law of the raw draws. -/
private theorem samplePriv_evalDistEq : samplePriv (C := C) =ᵈ privOfBits <$> ($ᵗ PrivBits C) := by
  refine EvalDistEq.symm (((uniformSample_prod_evalDistEq (α := C.Party → C.Party → BitVec 256)
    (β := (C.Term → BitVec 256) × (C.Pair → BitVec 256))).map privOfBits).trans ?_)
  simp only [samplePriv, sampleSeeds, samplePairKeys, bind_map_left, map_bind, map_pure]
  refine EvalDistEq.bind_right _ fun a => ?_
  refine (EvalDistEq.bind_left (uniformSample_prod_evalDistEq (α := C.Term → BitVec 256)
    (β := C.Pair → BitVec 256)) _).trans ?_
  simp only [bind_assoc, pure_bind, privOfBits]
  exact EvalDistEq.rfl

variable (D) in
/-- The merge of two raw draws that `mergePriv` reads, and its partner. -/
private def mergeBits (z : PrivBits C × PrivBits C) : PrivBits C × PrivBits C :=
  ((z.1.1, fun T => if Hidden D (.term T) then z.2.2.1 T else z.1.2.1 T,
      fun p => if Hidden D (.pair p) then z.2.2.2 p else z.1.2.2 p),
    (z.2.1, fun T => if Hidden D (.term T) then z.1.2.1 T else z.2.2.1 T,
      fun p => if Hidden D (.pair p) then z.1.2.2 p else z.2.2.2 p))

private theorem mergeBits_involutive : Function.Involutive (mergeBits (C := C) D) := by
  rintro ⟨⟨c, t, p⟩, ⟨c', t', p'⟩⟩
  refine Prod.ext (Prod.ext rfl (Prod.ext ?_ ?_)) (Prod.ext rfl (Prod.ext ?_ ?_)) <;> funext a <;>
    simp only [mergeBits] <;> split_ifs <;> rfl

/-- **Independent key draws** give the dealer's key distribution when open keys from one draw
are merged with hidden keys from another. -/
private theorem prEvent_samplePriv_merge (P : SeedPriv C → Prop) :
    Pr{let w ← samplePriv (C := C); let v ← samplePriv (C := C)}[P (mergePriv D w v)] =
      Pr{let m ← samplePriv (C := C)}[P m] := by
  have e : ∀ x y : PrivBits C,
      mergePriv D (privOfBits x) (privOfBits y) = privOfBits (mergeBits D (x, y)).1 := by
    rintro ⟨c, t, p⟩ ⟨c', t', p'⟩
    simp only [mergePriv, privOfBits, mergeBits, SeedPriv.mk.injEq, true_and]
    exact ⟨funext fun T => by split_ifs <;> rfl, funext fun q => by split_ifs <;> rfl⟩
  have hr : Pr{let m ← samplePriv (C := C)}[P m] = Pr{let z ← $ᵗ PrivBits C}[P (privOfBits z)] := by
    simpa only [prEvent_norm] using (samplePriv_evalDistEq (C := C)).prEvent_eq P
  have hl : Pr{let w ← samplePriv (C := C); let v ← samplePriv (C := C)}[P (mergePriv D w v)] =
      Pr{let x ← $ᵗ PrivBits C; let y ← $ᵗ PrivBits C}[
        P (mergePriv D (privOfBits x) (privOfBits y))] := by
    have h : (samplePriv (C := C) >>= fun w => samplePriv (C := C) >>= fun v =>
          (pure (P (mergePriv D w v)) : ProbComp Prop)) =ᵈ
        ($ᵗ PrivBits C >>= fun x => $ᵗ PrivBits C >>= fun y =>
          (pure (P (mergePriv D (privOfBits x) (privOfBits y))) : ProbComp Prop)) := by
      refine (EvalDistEq.bind_left samplePriv_evalDistEq _).trans ?_
      rw [bind_map_left]
      refine EvalDistEq.bind_right _ fun x => (EvalDistEq.bind_left samplePriv_evalDistEq _).trans ?_
      rw [bind_map_left]
    simpa only [prEvent_norm, id_map', id_eq] using h.prEvent_eq id
  rw [hl, hr, ← prEvent_uniformSample_fst_of_involutive _ (mergeBits_involutive (D := D))]
  simp only [e]

variable (D) in
/-- The draw of two private values and their merge has the law of one draw. -/
theorem mergePriv_evalDistEq :
    (samplePriv (C := C) >>= fun w => samplePriv (C := C) >>= fun v => pure (mergePriv D w v)) =ᵈ
      samplePriv (C := C) :=
  EvalDistEq.of_forall_prEvent_eq fun P => by
    simpa only [prEvent_norm] using prEvent_samplePriv_merge (D := D) P

section GameSplit

variable (D) (B : TopForger HashSpec C)

/-- The run of the forger in the rest of Game 4 with the hit flag split, on the dealer with the
parameter, the seeds, the pair keys and the top tree. It gives the hit flag. -/
def rowsHitRun (publicParam : BitVec 128) (seeds : C.Term → Seed) (pairKeys : C.Pair → Seed)
    (top : Tsig.TopTree) : OracleComp (unifSpec + HashSpec) Bool :=
  hitRunWith (Tsig.romHash C) D
    (fun dealer => do
      let top ← dealerForgerTop (Tsig.romHash C) true dealer
      let pads ← samplePads
      pure (top, pads))
    (fun pads top => topFlagAnswerWith (Tsig.romHash C) D
      (idealTopPart (Tsig.romHash C) D pads (signatureTarget (Tsig.romHash C) top))
      (dealerSearch (Tsig.romHash C)) top) B
    ⟨⟨top.root, Tsig.lanes2 publicParam⟩, top⟩
    ⟨⟨Tsig.lanes2 publicParam, seeds, pairKeys, top⟩, ∅, fun _ => none, fun _ => none⟩

/-- The rest of Game 4 with the hit flag split, after the draws of the dealer. It builds the top
tree on the seeds, runs the forger, and gives the key collision and the hit flag. -/
def rowsHitBody (publicParam : BitVec 128) (seeds : C.Term → Seed) (pairKeys : C.Pair → Seed) :
    OracleComp (unifSpec + HashSpec) (Bool × Bool) := do
  let top ← Tsig.topTree (Tsig.romHash C) (Tsig.lanes2 publicParam) seeds
  let hit ← rowsHitRun D B publicParam seeds pairKeys top
  pure (decide (KeyCollision (C := C) ⟨Tsig.lanes2 publicParam, seeds, pairKeys, top⟩), hit)

private theorem rowsHitGame_eq_body :
    rowsHitGame (Tsig.romHash C) D true B =
      (liftM ($ᵗ BitVec 128 : ProbComp _) : OracleComp (unifSpec + HashSpec) _) >>= fun publicParam =>
      (liftM ($ᵗ (C.Term → BitVec 256) : ProbComp _) : OracleComp (unifSpec + HashSpec) _) >>= fun seeds =>
      (liftM ($ᵗ (C.Pair → BitVec 256) : ProbComp _) : OracleComp (unifSpec + HashSpec) _) >>= fun pairKeys =>
      rowsHitBody D B publicParam (fun T => Tsig.lanes4 (seeds T)) (fun p => Tsig.lanes4 (pairKeys p)) := by
  simp only [rowsHitGame, hitGameWith, Tsig.scheme, Tsig.dealerKeyGen, rowsHitBody, rowsHitRun,
    bind_assoc, pure_bind]

/-- The draw of the parameter, of the private values of the open names and of the hidden names,
and the rest of Game 4 on the merged keys. -/
def rowsHitSplit (cache : HashSpec.QueryCache) : ProbComp (Bool × Bool) := do
  let publicParam ← $ᵗ BitVec 128
  let w ← samplePriv (C := C)
  let v ← samplePriv (C := C)
  (simulateQ HashSpec.romImpl (rowsHitBody D B publicParam (mergePriv D w v).term
    (mergePriv D w v).pair)).run' cache

/-- The rows game can draw open and hidden keys independently and run its continuation on their
merge. -/
private theorem prEvent_rowsHitGame_split (cache : HashSpec.QueryCache) (E : Bool × Bool → Prop) :
    Pr{let z ← runIn (lazyFrom cache) (rowsHitGame (Tsig.romHash C) D true B)}[E z] =
      Pr{let z ← rowsHitSplit D B cache}[E z] := by
  let rest : BitVec 128 → SeedPriv C → ProbComp Prop := fun publicParam m =>
    (fun z => E z) <$> (simulateQ HashSpec.romImpl (rowsHitBody D B publicParam m.term m.pair)).run' cache
  have hl : Pr{let z ← runIn (lazyFrom cache) (rowsHitGame (Tsig.romHash C) D true B)}[E z] =
      prEvent ($ᵗ BitVec 128 >>= fun publicParam => samplePriv (C := C) >>= rest publicParam) := by
    have hrun : runIn (lazyFrom cache) (rowsHitGame (Tsig.romHash C) D true B) =
        (simulateQ HashSpec.romImpl (rowsHitGame (Tsig.romHash C) D true B)).run' cache := rfl
    rw [hrun, rowsHitGame_eq_body, simulateQ_bind, roSim.run'_liftM_bind]
    simp only [rest, samplePriv, sampleSeeds, samplePairKeys, bind_map_left, bind_assoc, prEvent_norm]
    refine prEvent_bind_congr_of_support _ _ _ fun publicParam _ => ?_
    rw [OracleComp.prEvent_bind_const, simulateQ_bind, roSim.run'_liftM_bind]
    simp only [prEvent_norm]
    refine prEvent_bind_congr_of_support _ _ _ fun seeds _ => ?_
    rw [simulateQ_bind, roSim.run'_liftM_bind]
    simp only [prEvent_norm]
  have hr : Pr{let z ← rowsHitSplit D B cache}[E z] =
      prEvent ($ᵗ BitVec 128 >>= fun publicParam => samplePriv (C := C) >>= fun w =>
        samplePriv (C := C) >>= fun v => rest publicParam (mergePriv D w v)) := by
    simp only [rowsHitSplit, rest, prEvent_norm]
  rw [hl, hr]
  refine prEvent_bind_congr_of_support _ _ _ fun publicParam _ => ?_
  have h := (EvalDistEq.bind_left (mergePriv_evalDistEq D) (rest publicParam)).prEvent_eq id
  simpa only [prEvent_norm, id_map, id_map', id_eq, bind_assoc, pure_bind] using h.symm

/-- With bad private values the rest of Game 4 on the merged keys has a key collision. -/
private theorem prEvent_rowsHitBody_eq_zero (cache : HashSpec.QueryCache) (publicParam : BitVec 128)
    {w v : SeedPriv C} (h : ¬ TopGood D w v) :
    Pr{let z ← (simulateQ HashSpec.romImpl (rowsHitBody D B publicParam (mergePriv D w v).term
        (mergePriv D w v).pair)).run' cache}[z.1 = false ∧ z.2 = true] = 0 := by
  refine prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hfalse => h ?_
  have e : rowsHitBody D B publicParam (mergePriv D w v).term (mergePriv D w v).pair =
      (fun p : Tsig.TopTree × Bool => (decide (KeyCollision (C := C)
        ⟨Tsig.lanes2 publicParam, (mergePriv D w v).term, (mergePriv D w v).pair, p.1⟩), p.2)) <$>
        (Tsig.topTree (Tsig.romHash C) (Tsig.lanes2 publicParam) (mergePriv D w v).term >>= fun top =>
          (fun hit => (top, hit)) <$> rowsHitRun D B publicParam (mergePriv D w v).term
            (mergePriv D w v).pair top) := by
    simp only [rowsHitBody, map_bind, Functor.map_map, bind_pure_comp]
  rw [e] at hz
  simp only [simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map, support_map,
    Set.mem_image] at hz
  obtain ⟨p, -, rfl⟩ := hz
  exact topGood_of_not_keyCollision (Tsig.lanes2 publicParam) p.1.1 (by simpa using hfalse.1)

end GameSplit

variable (D) (Th : HashInput → HashOutput)

/-- **The named hidden-call bound** requires a run within the forger's charged query budget that
lists only logged inputs. For good hidden keys it bounds the collision-free rows game's hidden
hits by the probability of a listed hidden input. -/
def TopBodyLift : Prop :=
  ∀ (B : TopForger HashSpec C) (q : ℕ),
    (∀ out, IsQueryBoundP (B.main out) (IsTopForgerHash HashSpec C) q) →
      ∃ oa : BitVec 128 → SeedPriv C → OracleComp (DeriveSpec (TopX C D)) (List HashInput),
        (∀ publicParam w, IsQueryBoundP (oa publicParam w) (TopCharged D w) q) ∧
        (∀ publicParam w, ∀ z ∈ support ((simulateQ (deriveIdealImpl (topDset D w))
            (oa publicParam w)).run ⟨baseCache Th, ∅, []⟩), ∀ t ∈ z.1, t ∈ topDset D w →
              t ∈ z.2.log) ∧
        ∀ publicParam w v, TopGood D w v →
          Pr{let z ← (simulateQ HashSpec.romImpl (rowsHitBody D B publicParam
              (mergePriv D w v).term (mergePriv D w v).pair)).run' (baseCache Th)}[
              z.1 = false ∧ z.2 = true] ≤
            Pr{let y ← (simulateQ (deriveRealImpl (topEnc D v))
                (oa publicParam w)).run (baseCache Th)}[∃ t ∈ y.1, ∃ x, topEnc D v x = t]

/-- The named computation on merged keys and the hidden key comparison bound the forger's
queries at hidden inputs. -/
theorem topHiddenCallBound_of_bodyLift (hn : C.n ≤ 32) (lift : ∀ D : Coalition C, TopBodyLift D Th) :
    TopHiddenCallBound (C := C) Th := by
  intro D B q hq
  obtain ⟨oa, hcount, hlog, hle⟩ := lift D B q hq
  rw [prEvent_rowsHitGame_split]
  unfold rowsHitSplit
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun publicParam _ => ?_
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun w _ => ?_
  have hstep : Pr{let z ← samplePriv (C := C) >>= fun v =>
        (simulateQ HashSpec.romImpl (rowsHitBody D B publicParam (mergePriv D w v).term
          (mergePriv D w v).pair)).run' (baseCache Th)}[z.1 = false ∧ z.2 = true] ≤
      Pr{let x ← deriveRealPairs samplePriv (topEnc D) (oa publicParam w) (baseCache Th)}[
        TopGood D w x.1 ∧ ∃ t ∈ x.2.1, ∃ y, topEnc D x.1 y = t] := by
    refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun v => ?_
    rw [bind_pure_comp, prEvent_map]
    by_cases hv : TopGood D w v
    · exact (hle publicParam w v hv).trans (prEvent_mono _ _ _ fun z h => ⟨hv, h⟩)
    · rw [prEvent_rowsHitBody_eq_zero D B (baseCache Th) publicParam hv]
      exact zero_le
  refine hstep.trans ?_
  have h := prEvent_deriveReal_bind_le_of_bad samplePriv (topEnc D) (TopGood D w)
    (fun _ h => topEnc_injective hn h) (fun _ h x => topEnc_mem h x) (baseCache Th)
    (fun v _ x => baseCache_topEnc Th v x) _ (prEvent_topEnc_le hn w) (TopCharged D w)
    (fun _ h => h) (oa publicParam w) q (hcount publicParam w)
    (fun v x => ∃ t ∈ x.1, ∃ y, topEnc D v y = t)
    (fun v hv z hz ⟨t, ht, y, hy⟩ =>
      ⟨t, hlog publicParam w z hz t ht (hy ▸ topEnc_mem hv y), y, hy⟩)
  refine h.trans ?_
  rw [← mul_assoc]
  gcongr
  exact_mod_cast Nat.mul_le_mul_left q length_hiddenNames_le_keys

end ThresholdLeanXmss.Dkg.TreeGeneration
