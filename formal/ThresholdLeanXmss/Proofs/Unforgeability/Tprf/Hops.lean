module

public import ThresholdLeanXmss.Proofs.Unforgeability.Tprf.Stopped
public import ThresholdLeanXmss.Proofs.Bytes.Bytes
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.EvalDist.Monad.UniformTable

/-!
# The five hops of the simulation claim and the single charge

Each hop is a named `Prop` on the stopped experiment of `Stopped.lean`.
`simulationClaim_of_hops` proves that the hops and the charge give `SimulationClaim`.

| Hop | Claim | Lemma |
| --- | --- | --- |
| 1 | `SplitHop` | `Layout.prf_tagged`, `Layout.mask_tagged`. The predicate `Tagged` splits the random oracle |
| 2 | `EagerHop` | `Layout`, `Layout.prf_injective`, `Layout.slotOf_eq` |
| 3 | `FiberHop` | `FiberLaw`, `FiberSum` |
| 4 | `LazyHop` | `LazyState.Slack`, `exists_free_term`, `not_mem_of_mem_L` |
| 5 | `BytesHop` | `Layout.slotOf_eq`, `lowHalf_programmed` |

The charge is `stopError`. `FirstHit` bounds the hit of one term by `FirstHitShadow` and
`probEvent_resample`, and `SeedCollision` is the birthday bound.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Tprf

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open EthLib.Cryptography.SufCma (randomOracleModel runIn)
open EthLib.Cryptography.Hash.Keccak (Lanes2 Lanes4 digestEquiv)
open EthLib.Base (listEquivByteArray)
open Tsig (Point Hash prfInput maskInput)

variable {C : Committee}

/-! ## The stop is attached to the real experiment and removed from the ideal experiment -/

/-- The real experiment gives `true` at most as often as the real world before the stop, plus the
stop. -/
def RealStopped (C : Committee) : Prop :=
  ∀ distinguisher : OracleComp (DistinguisherSpec C) Bool,
    Pr{let b ← runIn (randomOracleModel HashSpec) (realExperiment true distinguisher)}[b = true] ≤
      Pr{let r ← (realWorld C).run distinguisher}[r.1 = true ∧ r.2 = none] +
        Pr{let r ← (realWorld C).run distinguisher}[r.2.isSome]

/-- The ideal world before the stop gives `true` at most as often as the ideal experiment. -/
def IdealStopped (C : Committee) : Prop :=
  ∀ distinguisher : OracleComp (DistinguisherSpec C) Bool,
    Pr{let r ← (idealWorld C).run distinguisher}[r.1 = true ∧ r.2 = none] ≤
      Pr{let b ← runIn (randomOracleModel HashSpec) (idealExperiment true (simulator C) distinguisher)}[b = true]

/-! ## The layout of the tagged hash inputs -/

/-- The fact on the bytes of a point that hop 2 and hop 5 use. `layout` of `LayoutProof.lean` proves
it. -/
structure Layout : Prop where
  encode_injective : Function.Injective Point.encode

/-- The bytes of a PRF input as a hash input. -/
theorem symm_prfInput (seed : Seed) (x : Point) :
    listEquivByteArray.symm (prfInput seed x) = Tsig.tag "thlxmss-prf" ++ seed.bytes.toList ++ x.bytes :=
  Tsig.prfHashInput_eq seed x

/-- The bytes of a PRF input give its seed and its point. -/
theorem Layout.prf_injective (layout : Layout) {seed seed' : Seed} {x x' : Point}
    (h : prfInput seed x = prfInput seed' x') : seed = seed' ∧ x = x' := by
  have h' := congrArg listEquivByteArray.symm h
  rw [symm_prfInput, symm_prfInput] at h'
  obtain ⟨hleft, hright⟩ := List.append_inj h' (by simp)
  exact ⟨Lanes4.bytes_injective (Vector.toList_inj.mp (List.append_cancel_left hleft)),
    layout.encode_injective (Lanes2.bytes_injective (Vector.toList_inj.mp hright))⟩

/-- A PRF input is tagged. -/
theorem Layout.prf_tagged (seed : Seed) (x : Point) : Tagged (listEquivByteArray.symm (prfInput seed x)) := by
  left
  rw [symm_prfInput, List.append_assoc]
  exact List.take_left' (Tsig.length_tag _ (by decide +kernel))

/-- A mask input is tagged. -/
theorem Layout.mask_tagged (key : Seed) (x : Point) (message : Message) (J : C.Quorum) :
    Tagged (listEquivByteArray.symm (maskInput key x message J)) := by
  right
  have h : listEquivByteArray.symm (maskInput key x message J) = Tsig.maskHashInput key x message J := rfl
  rw [h, Tsig.maskHashInput_eq]
  simp only [List.append_assoc]
  exact List.take_left' (Tsig.length_tag _ (by decide +kernel))

/-- The bytes at the place of the key of a PRF input are the bytes of its seed. -/
theorem Layout.prf_key (seed : Seed) (x : Point) :
    keyBytes (listEquivByteArray.symm (prfInput seed x)) = seed.bytes.toList := by
  rw [symm_prfInput, List.append_assoc, keyBytes,
    List.drop_left' (Tsig.length_tag _ (by decide +kernel))]
  exact List.take_left' (by simp)

/-- A PRF input is no mask input. -/
theorem Layout.prf_ne_mask (seed key : Seed) (x x' : Point) (message : Message) (J : C.Quorum) :
    listEquivByteArray.symm (prfInput seed x) ≠ listEquivByteArray.symm (maskInput key x' message J) :=
  Tsig.prfHashInput_ne_maskHashInput seed key x x' message J

/-- With distinct seeds, the bytes of a term slot give the slot. -/
theorem Layout.slotOf_eq (layout : Layout) {seeds : C.Term → Seed} (hseeds : Function.Injective seeds)
    (T : C.Term) (x : Point) : slotOf seeds (listEquivByteArray.symm (prfInput (seeds T) x)) = some (T, x) := by
  unfold slotOf
  split
  · next h =>
    obtain ⟨hseed, hx⟩ := layout.prf_injective (listEquivByteArray.symm.injective h.choose_spec)
    exact congrArg some (Prod.ext (hseeds hseed) hx)
  · next h => exact absurd ⟨(T, x), rfl⟩ h

/-- A mask input has no term slot. -/
theorem slotOf_mask (seeds : C.Term → Seed) (key : Seed) (x : Point) (message : Message) (J : C.Quorum) :
    slotOf seeds (listEquivByteArray.symm (maskInput key x message J)) = none := by
  unfold slotOf
  split
  · next h => exact absurd h.choose_spec (Layout.prf_ne_mask _ _ _ _ _ _)
  · rfl

/-! ## The five hops -/

/-- Hop 1. The random oracle is two lazy tables, one for the tagged inputs and one for the rest.
A malformed tagged input is in the tagged table. -/
def SplitHop (C : Committee) : Prop := (realWorld C).AgreesBeforeStop (splitWorld C).world

/-- Hop 2. With distinct seeds, each term slot is one byte string. So the lazy values of the slots
are a table that is sampled at the start. -/
def EagerHop (C : Committee) : Prop := (splitWorld C).world.AgreesBeforeStop (eagerWorld C false).world

/-- Hop 3. The table of the term slots with `f` sampled first has the law of the uniform table. -/
def FiberHop (C : Committee) : Prop := (eagerWorld C false).world.AgreesBeforeStop (eagerWorld C true).world

/-- Hop 4. The lazy completion gives the law of the table with `F = f`, while each point that
is not exposed has a term slot with no value. -/
def LazyHop (C : Committee) : Prop := (eagerWorld C true).world.AgreesBeforeStop (lazyWorld C).world

/-- Hop 5. The term slots of the lazy world are the entries of the table of the simulator at
their bytes. -/
def BytesHop (C : Committee) : Prop := (lazyWorld C).world.AgreesBeforeStop (idealWorld C)

/-! ## The lemmas of hop 3 -/

/-- The slots of `fiberSlots` sum to `f` at each point. `fiberSum` of `HopFacts.lean` proves it. -/
def FiberSum (C : Committee) : Prop :=
  ∀ (f : Point → Digest) (u : C.Term × Point → HashOutput) (x : Point),
    termSum (fun T => lowHalf (fiberSlots f u (T, x))) = f x

/-- `f` first. A uniform `f` and then `fiberSlots` have the joint law of a uniform table with its
sums. The change of variables keeps each high half and each low half but the one of the first
term. -/
def FiberLaw (C : Committee) : Prop :=
  ∀ p : (Point → Digest) × (C.Term × Point → HashOutput) → Prop,
    Pr{let f ← $ᵗ (Point → BitVec 128); let u ← $ᵗ (C.Term × Point → HashOutput)}[
        p (fun x => Tsig.lanes2 (f x), fiberSlots (fun x => Tsig.lanes2 (f x)) u)] =
      Pr{let u ← $ᵗ (C.Term × Point → HashOutput)}[p (fun x => termSum fun T => lowHalf (u (T, x)), u)]

/-! ## The lemmas of hop 4: the cache has a free slot at each point that is not exposed -/

/-- Each set of at most `t - 1` operators is in a term. -/
theorem exists_term_superset (S : Finset C.Party) (h : S.card ≤ C.t - 1) : ∃ T : C.Term, S ⊆ T.1 := by
  have hn : C.t - 1 ≤ Fintype.card C.Party := by
    have := C.one_le_t
    simp only [Fintype.card_fin, Committee.n]
    omega
  obtain ⟨T, hS, -, hT⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ S) h
    (by rwa [Finset.card_univ])
  exact ⟨⟨T, hT⟩, hS⟩

/-- A point that is not exposed has a term that holds each corrupt operator and each operator with
a share at the point. The premise is the rule of one context. -/
theorem exists_free_term (log : Log C) (x : Point) (hx : ¬log.Exposed x)
    (hcontext : ∀ ec ec', (log.queried x ec).Nonempty → (log.queried x ec').Nonempty → ec = ec') :
    ∃ T : C.Term, Hidden log.corrupt T ∧ ∀ ec, log.queried x ec ⊆ T.1 := by
  have hcard : ∀ ec, (log.corrupt ∪ log.queried x ec).card ≤ C.t - 1 := fun ec =>
    Nat.le_sub_one_of_lt (not_le.mp fun h => hx ⟨ec, h⟩)
  by_cases hsome : ∃ ec, (log.queried x ec).Nonempty
  · obtain ⟨ec, hec⟩ := hsome
    obtain ⟨T, hT⟩ := exists_term_superset _ (hcard ec)
    refine ⟨T, Finset.union_subset_left hT, fun ec' => ?_⟩
    by_cases hec' : (log.queried x ec').Nonempty
    · exact hcontext ec ec' hec hec' ▸ Finset.union_subset_right hT
    · rw [Finset.not_nonempty_iff_eq_empty.mp hec']
      exact Finset.empty_subset _
  · obtain ⟨T, hT⟩ := exists_term_superset _ (hcard ⟨0, 0, 0, 0⟩)
    refine ⟨T, Finset.union_subset_left hT, fun ec => ?_⟩
    rw [Finset.not_nonempty_iff_eq_empty.mp fun h => hsome ⟨ec, h⟩]
    exact Finset.empty_subset _

/-- A share of operator `i` reads only terms that `i` is not in, for each quorum. -/
theorem not_mem_of_mem_L {J : C.Quorum} {i : C.Party} {T : C.Term} (h : T ∈ Tsig.L J i) : i ∉ T.1 := by
  simp only [Tsig.L, Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact (Finset.mem_sdiff.mp (Finset.mem_of_min h)).2

/-- The invariant of the cache, at each point that is not completed. A term has no value in the
cache there if it holds each corrupt operator and each operator with a share at the point. -/
def LazyState.Slack (st : LazyState C) (log : Log C) : Prop :=
  ∀ x ∉ st.completed, ∀ T : C.Term, Hidden log.corrupt T → (∀ ec, log.queried x ec ⊆ T.1) → st.cache (T, x) = none

/-! ## The lemmas of hop 5 -/

/-- A programmed hash answer has the wanted value as the digest that `F` and `Eval'` read. -/
def LowHalfProgrammed : Prop := ∀ (value : Digest) (rest : HashOutput), lowHalf (programmed value rest) = value

/-! ## The single charge -/

/-- `M`, the count of the terms. -/
def termCount (C : Committee) : ℕ := C.n.choose (C.t - 1)

/-- The master key with another seed of one term. -/
def MasterKey.withSeed (master : MasterKey C) (T : C.Term) (seed : BitVec 256) : MasterKey C :=
  { master with seeds := Function.update master.seeds T (Tsig.lanes4 seed) }

/-- The stopped eager world from fixed start values. -/
def shadowRun {α : Type} (distinguisher : OracleComp (DistinguisherSpec C) α) (master : MasterKey C)
    (f : Point → BitVec 128) (u : C.Term × Point → HashOutput) : ProbComp (α × Option (Stop C)) :=
  runIn (randomOracleModel HashSpec)
    ((eagerWorld C false).world.stoppedFrom distinguisher (eagerState false master f u, Log.empty))

/-- The shadow execution. The eager world runs with each value of the seed of one term, and each
other start value is fixed. Over all values of that seed, the first hits of the term have a weight
of at most `q`. No guess has a fixed conditional probability here. -/
def FirstHitShadow (C : Committee) : Prop :=
  ∀ (q : ℕ) {α : Type} (distinguisher : OracleComp (DistinguisherSpec C) α),
    IsQueryBoundP distinguisher (IsDistinguisherHash C) q →
    ∀ (T : C.Term) (master : MasterKey C) (f : Point → BitVec 128) (u : C.Term × Point → HashOutput),
      ∑ seed : BitVec 256, Pr{let r ← shadowRun distinguisher (master.withSeed T seed) f u}[r.2 = some (.hit T)] ≤
        (q : ℝ≥0∞)

/-- The resampling of one value of a uniform function. If the event has a weight of at most `c` over
all values at `d`, then it has a probability of at most `c / card R`. -/
theorem probEvent_resample {D R β : Type} [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R] [SampleableType R]
    [SampleableType (D → R)] (d : D) (X : (D → R) → ProbComp β) (E : β → Prop) (c : ℝ≥0∞)
    (h : ∀ g, ∑ u : R, Pr{let z ← X (Function.update g d u)}[E z] ≤ c) :
    Pr{let z ← $ᵗ (D → R) >>= X}[E z] ≤ c / Fintype.card R := by
  have he : Pr{let z ← $ᵗ (D → R) >>= X}[E z] =
      Pr{let z ← ($ᵗ (D → R)) >>= fun g => ($ᵗ R) >>= fun u => X (Function.update g d u)}[E z] := by
    let : MeasurableSpace R := ⊤
    let : MeasurableSpace β := ⊤
    have hupd : (($ᵗ R) >>= fun u => ($ᵗ (D → R)) >>= fun g => X (Function.update g d u)) =ᵈ ($ᵗ (D → R) >>= X) :=
      EvalDistEq.of_evalDist_eq (evalDist_bind_bind_update ($ᵗ R) ($ᵗ (D → R))
        SampleableType.evalDist_uniformSample SampleableType.evalDist_uniformSample d X)
    exact ((OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans hupd).symm.prEvent_eq E
  rw [he]
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun g _ => ?_
  rw [prEvent_bind_eq_sum_fintype]
  simp only [SampleableType.prEvent_uniformSample_eq_singleton]
  rw [← Finset.mul_sum, div_eq_mul_inv, mul_comm]
  exact mul_le_mul_left (h g) _

/-- The first hit of one term costs at most `q / 2^256`. -/
def FirstHit (C : Committee) : Prop :=
  ∀ (q : ℕ) {α : Type} (distinguisher : OracleComp (DistinguisherSpec C) α),
    IsQueryBoundP distinguisher (IsDistinguisherHash C) q →
    ∀ T : C.Term, Pr{let r ← (eagerWorld C false).world.run distinguisher}[r.2 = some (.hit T)] ≤
      (q : ℝ≥0∞) / 2 ^ 256

/-- The birthday bound for two terms with one seed. -/
def SeedCollision (C : Committee) : Prop :=
  ∀ {α : Type} (distinguisher : OracleComp (DistinguisherSpec C) α),
    Pr{let r ← (eagerWorld C false).world.run distinguisher}[r.2 = some .collision] ≤
      (((termCount C).choose 2 : ℕ) : ℝ≥0∞) / 2 ^ 256

/-- The charge of the stop, `(M * q + C(M, 2)) / 2^256`. -/
def stopError (C : Committee) (q : ℕ) : ℝ≥0∞ :=
  ((termCount C * q + (termCount C).choose 2 : ℕ) : ℝ≥0∞) / 2 ^ 256

/-- The charge of the stop is at most the error `(N * q + N^2) / 2^256` of `SimulationClaim`. -/
theorem stopError_le_simulationError (C : Committee) (q : ℕ) : stopError C q ≤ simulationError C q := by
  have hM : termCount C ≤ hiddenKeys C := Nat.le_add_right _ _
  have hchoose : (termCount C).choose 2 ≤ hiddenKeys C ^ 2 := by
    rw [Nat.choose_two_right]
    calc termCount C * (termCount C - 1) / 2 ≤ termCount C * (termCount C - 1) := Nat.div_le_self _ _
      _ ≤ termCount C * termCount C := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = termCount C ^ 2 := (sq _).symm
      _ ≤ hiddenKeys C ^ 2 := Nat.pow_le_pow_left hM 2
  exact ENNReal.div_le_div_right (Nat.cast_le.mpr (Nat.add_le_add (Nat.mul_le_mul_right q hM) hchoose)) _

/-- The count of the terms. -/
theorem card_term (C : Committee) : Fintype.card C.Term = termCount C := by
  simp [termCount, Committee.Term, Committee.n]

/-- The union bound over the causes of a stop. -/
theorem stop_le_sum {α : Type} (mx : ProbComp (α × Option (Stop C))) (collision hit : ℝ≥0∞)
    (hcollision : Pr{let r ← mx}[r.2 = some .collision] ≤ collision)
    (hhit : ∀ T : C.Term, Pr{let r ← mx}[r.2 = some (.hit T)] ≤ hit) :
    Pr{let r ← mx}[r.2.isSome] ≤ collision + termCount C * hit := by
  refine (prEvent_mono mx _ (fun r => r.2 = some .collision ∨ ∃ T, r.2 = some (.hit T)) fun r hr => ?_).trans ?_
  · obtain ⟨stop, hstop⟩ := Option.isSome_iff_exists.mp hr
    cases stop with
    | collision => exact Or.inl hstop
    | hit T => exact Or.inr ⟨T, hstop⟩
  · refine (prEvent_or_le mx _ _).trans (add_le_add hcollision ((prEvent_exists_le mx _).trans ?_))
    refine (Finset.sum_le_sum fun T _ => hhit T).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, card_term, nsmul_eq_mul]

/-- The first hits and the birthday bound give the charge of the stop. -/
theorem stop_le_stopError (hhit : FirstHit C) (hcollision : SeedCollision C) (q : ℕ) {α : Type}
    (distinguisher : OracleComp (DistinguisherSpec C) α) (hq : IsQueryBoundP distinguisher (IsDistinguisherHash C) q) :
    Pr{let r ← (eagerWorld C false).world.run distinguisher}[r.2.isSome] ≤ stopError C q := by
  refine (stop_le_sum _ _ _ (hcollision distinguisher) (hhit q distinguisher hq)).trans (le_of_eq ?_)
  rw [stopError, Nat.cast_add, Nat.cast_mul, ENNReal.add_div, mul_div_assoc, add_comm]

/-- The real experiment against the ideal experiment, from the agreement before the stop and one
charge of the stop. -/
theorem simulates_of_stopped (hreal : RealStopped C) (hideal : IdealStopped C) (q : ℕ)
    (distinguisher : OracleComp (DistinguisherSpec C) Bool)
    (hgood : Pr{let r ← (realWorld C).run distinguisher}[r.1 = true ∧ r.2 = none] =
      Pr{let r ← (idealWorld C).run distinguisher}[r.1 = true ∧ r.2 = none])
    (hstop : Pr{let r ← (realWorld C).run distinguisher}[r.2.isSome] ≤ simulationError C q) :
    Pr{let b ← runIn (randomOracleModel HashSpec) (realExperiment true distinguisher)}[b = true] ≤
      Pr{let b ← runIn (randomOracleModel HashSpec) (idealExperiment true (simulator C) distinguisher)}[b = true] +
        simulationError C q := by
  refine (hreal distinguisher).trans ?_
  rw [hgood]
  exact add_le_add (hideal distinguisher) hstop

/-- The hops and the single charge give the simulation claim. The stop is charged one time, in the
eager world, because each world has the same probability of the stop. -/
theorem simulationClaim_of_hops (hreal : RealStopped C) (h1 : SplitHop C) (h2 : EagerHop C) (h3 : FiberHop C)
    (h4 : LazyHop C) (h5 : BytesHop C) (hideal : IdealStopped C) (hhit : FirstHit C)
    (hcollision : SeedCollision C) : SimulationClaim C := fun q distinguisher hq =>
  simulates_of_stopped hreal hideal q distinguisher
    ((h1.trans (h2.trans (h3.trans (h4.trans h5)))) distinguisher (· = true))
    ((World.AgreesBeforeStop.stop_eq (World.AgreesBeforeStop.trans h1 h2) distinguisher).trans_le
      ((stop_le_stopError hhit hcollision q distinguisher hq).trans (stopError_le_simulationError C q)))

end ThresholdLeanXmss.Tprf
