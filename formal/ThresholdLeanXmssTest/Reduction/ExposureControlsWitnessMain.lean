module

public import ThresholdLeanXmssTest.Reduction.ExposureControlsWitness

/-!
# The two-release witness of the two-leaf control

There is a supported staged initialization from which two calls of `releaseAt`, one after the
other, release a share at leaf 0 and at leaf 1 of the same bottom tree.
The runs are in the random-oracle model, and each of the three prefix adversaries has a reachable
trace with both releases.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.ExposureControlsWitness

open OracleComp OracleSpec
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open EthLib.Base (listEquivByteArray)
open LeanXmssStaged (PublicKeyA schemeA)
open ThresholdLeanXmss.Tprf ThresholdLeanXmss.Reduction.StagedCoupling ThresholdLeanXmss.Reduction.StagedRun
open ThresholdLeanXmss.Reduction.StagedCoupling.RunCommon
open Tsig (Point)

-- A hypothesis `z ∈ support prog` used as a term makes Lean unfold the whole program otherwise.
attribute [local irreducible] MonadAttach.support

/-! ## The start -/

/-- Distinct seeds for the three terms of `C₂`. -/
def termSeed (T : C₂.Term) : BitVec 256 := BitVec.ofNat 256 (T.1.sum Fin.val)

theorem termSeed_injective : Function.Injective termSeed := by
  unfold Function.Injective termSeed
  decide +kernel

/-- The simulator state with the distinct seeds `termSeed`, a supported draw of `(simulator
C₂).init`. -/
def simStart : SimulatorState C₂ := ⟨⟨fun T => Tsig.lanes4 (termSeed T), fun _ => Tsig.lanes4 0⟩, fun _ => none, [], []⟩

theorem simStart_mem : simStart ∈ support (simulator C₂).init := by
  simp only [simulator, sampleMasterKey, bind_assoc, pure_bind]
  refine (mem_support_bind_iff _ _ _).2 ⟨termSeed, mem_support_uniformSample _, ?_⟩
  refine (mem_support_bind_iff _ _ _).2 ⟨fun _ => 0, mem_support_uniformSample _, ?_⟩
  exact (mem_support_pure_iff _ _).2 rfl

/-- The actual staged key generation under `good` and the simulator draw `simStart` give a world
that is ready at each leaf index. -/
theorem start_ready : ∃ (keys : PublicKeyA × LeanXmssStaged.StateA) (c₀ : HashSpec.QueryCache),
    (keys, c₀) ∈ support ((simulateQ HashSpec.romImpl schemeA.keyGen).run ∅) ∧
      ∀ e, Ready keys.1 e ⟨RState.init simStart, keys.2, [], c₀⟩ := by
  obtain ⟨p, hp⟩ := support_nonempty (answersRun good schemeA.keyGen ∅)
  obtain ⟨hk, hag, hrom⟩ := StartProof.keyGen_answers good p hp
  obtain ⟨xpk, xsk, hX, -, hi⟩ := ShareCommon.keyGen_fields (ShareCommon.keygenUnder_id hk)
  have hcache : xsk.cache = [] := by
    have := congrArg (fun q => q.2.cache) hX
    simp only at this
    rw [← this]
    rfl
  refine ⟨p.1, p.2, hrom, fun e => ⟨hag, rfl, ⟨rfl, fun _ => .inl rfl, fun _ _ => by simp [Log.empty, RState.init],
    fun _ _ h => by simp [Log.empty, RState.init] at h⟩, fun _ => rfl, rfl, rfl, rfl, by rw [hi], ?_, rfl, List.not_mem_nil,
    fun e' => ?_, .inl ⟨rfl, by rw [hi]; exact hcache⟩⟩⟩
  · exact fun T T' h => termSeed_injective (Charge.lanes4_injective h)
  · rw [((StartProof.fixedKey (C := C₂)) good _ _ _ hk).2.1 e', commitment_good]

/-! ## The witness -/

/-- The world after the actual staged initialization with the draw `simStart`. -/
abbrev w₀ (keys : PublicKeyA × LeanXmssStaged.StateA) (c₀ : HashSpec.QueryCache) : StagedRun.World C₂ :=
  ⟨RState.init simStart, keys.2, [], c₀⟩

/-- The two releases under `good`, with the first entry kept by the second release. -/
theorem two_good : ∃ (keys : PublicKeyA × LeanXmssStaged.StateA) (c₀ : HashSpec.QueryCache)
      (y₁ y₂ : Option (Vector (Option Digest) V) × StagedRun.World C₂),
      (keys, c₀) ∈ support ((simulateQ HashSpec.romImpl schemeA.keyGen).run ∅) ∧ c₀.AgreesWithFn good ∧
      y₁ ∈ support (rightRun good (simulateQ (ownR (C := C₂) + operatorR (C := C₂) keys.1)
        (releaseAt i₀ j₀ J₀ 0 m₀)) (w₀ keys c₀)) ∧ y₁.2.cache.AgreesWithFn good ∧
      y₂ ∈ support (rightRun good (simulateQ (ownR (C := C₂) + operatorR (C := C₂) keys.1)
        (releaseAt i₀ j₀ J₀ 1 m₀)) y₁.2) ∧ ReleasedIn y₁.2.r.operatorLog i₀ 0 m₀ ∧
      ReleasedIn y₂.2.r.operatorLog i₀ 0 m₀ ∧ ReleasedIn y₂.2.r.operatorLog i₀ 1 m₀ := by
  obtain ⟨keys, c₀, hrom, hready⟩ := start_ready
  obtain ⟨y₁, hy₁⟩ := support_nonempty (rightRun good (simulateQ (ownR (C := C₂) + operatorR (C := C₂) keys.1)
    (releaseAt i₀ j₀ J₀ 0 m₀)) (w₀ keys c₀))
  have hw₁ := ready_after keys.1 (e := 0) (e' := 1) (by decide) rfl _ (hready 0) (hready 1) y₁ hy₁
  obtain ⟨y₂, hy₂⟩ := support_nonempty (rightRun good (simulateQ (ownR (C := C₂) + operatorR (C := C₂) keys.1)
    (releaseAt i₀ j₀ J₀ 1 m₀)) y₁.2)
  have hrun₁ := (rightRun_support _ _ (hready 0).agrees y₁ hy₁).1
  have hrun₂ := (rightRun_support _ _ hw₁.agrees y₂ hy₂).1
  obtain ⟨hq, hfi, -⟩ := ExposureControls.start_quiet (i := i₀) (D := ExposureControls.twoLeaves 0 1)
    (w := w₀ keys c₀) ⟨simStart, rfl⟩
  obtain ⟨q₁, f₁, -⟩ := ExposureControls.release_block rfl keys.1 (D := ExposureControls.twoLeaves 0 1) (.inl rfl)
    _ _ ⟨rfl, hq, hfi⟩ y₁ hrun₁
  obtain ⟨-, -, -, o₂, -⟩ := ExposureControls.release_block rfl keys.1 (D := ExposureControls.twoLeaves 0 1)
    (.inr rfl) y₁.2 y₁.2 ⟨rfl, q₁, f₁⟩ y₂ hrun₂
  have hr₁ := (release_one _ _ _ (hready 0) y₁ hy₁).1
  exact ⟨keys, c₀, y₁, y₂, hrom, (hready 0).agrees, hy₁, hw₁.agrees, hy₂, hr₁, (o₂ 0 m₀ (by decide)).2 hr₁,
    (release_one _ _ _ hw₁ y₂ hy₂).1⟩

/-- There is a supported staged initialization, a simulator start and a supported run of the first
`releaseAt` that releases a share at leaf 0. A supported run of the second `releaseAt` from its last
state releases a share at leaf 1 of the same bottom tree and keeps the first entry. The runs are in
the random-oracle model. -/
theorem twoRelease :
    ∃ (keys : PublicKeyA × LeanXmssStaged.StateA) (c₀ : HashSpec.QueryCache) (sim : SimulatorState C₂)
      (y₁ y₂ : Option (Vector (Option Digest) V) × StagedRun.World C₂),
      (keys, c₀) ∈ support ((simulateQ HashSpec.romImpl schemeA.keyGen).run ∅) ∧
      sim ∈ support (simulator C₂).init ∧
      y₁ ∈ support (runW (simulateQ (ownR (C := C₂) + operatorR (C := C₂) keys.1) (releaseAt i₀ j₀ J₀ 0 m₀))
        ⟨RState.init sim, keys.2, [], c₀⟩) ∧ ReleasedIn y₁.2.r.operatorLog i₀ 0 m₀ ∧
      y₂ ∈ support (runW (simulateQ (ownR (C := C₂) + operatorR (C := C₂) keys.1) (releaseAt i₀ j₀ J₀ 1 m₀)) y₁.2) ∧
      ReleasedIn y₂.2.r.operatorLog i₀ 0 m₀ ∧ ReleasedIn y₂.2.r.operatorLog i₀ 1 m₀ := by
  obtain ⟨keys, c₀, y₁, y₂, hrom, hag, hy₁, hag₁, hy₂, hr₁, hr₁', hr₂⟩ := two_good
  exact ⟨keys, c₀, simStart, y₁, y₂, hrom, simStart_mem, (rightRun_support _ _ hag y₁ hy₁).1, hr₁,
    (rightRun_support _ _ hag₁ y₂ hy₂).1, hr₁', hr₂⟩

/-! ## The whole trace -/

/-- A supported run of `R A` from the actual key generation is the start of a reachable trace. -/
theorem reachable_of_run (A : Tsig.Adversary HashSpec C₂) (keys : PublicKeyA × LeanXmssStaged.StateA)
    (c₀ : HashSpec.QueryCache) (hk : (keys, c₀) ∈ support ((simulateQ HashSpec.romImpl schemeA.keyGen).run ∅))
    (r : RState C₂) (z : Tsig.Forgery × StagedRun.World C₂)
    (hz : z ∈ support (runW (runRM A keys.1) ⟨r, keys.2, [], c₀⟩)) : ∃ tr, Reachable A tr ∧ tr.state = z.2.r := by
  simp only [runW, support_map, Set.mem_image] at hz
  obtain ⟨a, ha, rfl⟩ := hz
  rw [← runR_eq A keys.1 r] at ha
  unfold Reachable
  rw [SufCma.runIn_randomOracleModel]
  unfold stagedShadow
  simp only [simulateQ_bind, simulateQ_pure, StateT.run'_eq, StateT.run_bind, StateT.run_pure,
    support_map, support_bind, Set.mem_image, Set.mem_iUnion, support_pure, Set.mem_singleton_iff, exists_prop]
  exact ⟨_, ⟨_, ⟨(keys, c₀), hk, a, ha, _, (support_nonempty _).some_mem, _, (support_nonempty _).some_mem, rfl⟩,
    rfl⟩, rfl⟩

/-- The adversary that releases at leaves 0 and 1 and then runs `cont`. -/
def releasesThen (cont : OracleComp (AdversarySpec C₂) Tsig.Forgery) : Tsig.Adversary HashSpec C₂ :=
  ⟨fun _ => do
    let _ ← releaseAt i₀ j₀ J₀ 0 m₀
    let _ ← releaseAt i₀ j₀ J₀ 1 m₀
    cont⟩

/-- The two releases, then a continuation that keeps each share-bearing entry, give a reachable
trace with both entries. -/
theorem witness_cont (cont : OracleComp (AdversarySpec C₂) Tsig.Forgery)
    (hcont : ∀ pk w z e, z ∈ support (runW (simulateQ (ownR (C := C₂) + operatorR (C := C₂) pk) cont) w) →
      ReleasedIn w.r.operatorLog i₀ e m₀ → ReleasedIn z.2.r.operatorLog i₀ e m₀) :
    ∃ trace : StagedTrace C₂, Reachable (releasesThen cont) trace ∧
      ReleasedIn trace.state.operatorLog i₀ 0 m₀ ∧ ReleasedIn trace.state.operatorLog i₀ 1 m₀ := by
  obtain ⟨keys, c₀, y₁, y₂, hrom, hag, hy₁, hag₁, hy₂, -, hr₁, hr₂⟩ := two_good
  have hag₂ := (rightRun_support _ _ hag₁ y₂ hy₂).2
  obtain ⟨z, hz⟩ := support_nonempty (rightRun good (simulateQ (ownR (C := C₂) + operatorR (C := C₂) keys.1) cont) y₂.2)
  have hz' : z ∈ support (rightRun good (runRM (releasesThen cont) keys.1) (w₀ keys c₀)) := by
    unfold runRM
    rw [rightRun_bind, mem_support_bind_iff]
    refine ⟨(simStart, w₀ keys c₀), ?_, ?_⟩
    · rw [StagedTreeProof.rightRun_probComp, support_map]
      exact ⟨simStart, simStart_mem, rfl⟩
    rw [rightRun_bind, rightRun_modify, pure_bind]
    simp only [releasesThen, simulateQ_bind]
    rw [rightRun_bind, mem_support_bind_iff]
    refine ⟨y₁, hy₁, ?_⟩
    rw [rightRun_bind, mem_support_bind_iff]
    exact ⟨y₂, hy₂, hz⟩
  have hzr := (rightRun_support _ _ hag₂ z hz).1
  obtain ⟨trace, hreach, hstate⟩ := reachable_of_run _ keys c₀ hrom _ _ (rightRun_support _ _ hag _ hz').1
  exact ⟨trace, hreach, hstate ▸ hcont _ _ _ _ hzr hr₁, hstate ▸ hcont _ _ _ _ hzr hr₂⟩

/-- A corruption keeps each entry of the operator log. -/
theorem corrupt_keeps (pk : PublicKeyA) (k : C₂.Party) (w : StagedRun.World C₂) (z : Option (Tsig.Keys C₂) × StagedRun.World C₂)
    (hz : z ∈ support (runW (operatorR pk (.corrupt k)) w)) (e : LeafIndex) (h : ReleasedIn w.r.operatorLog i₀ e m₀) :
    ReleasedIn z.2.r.operatorLog i₀ e m₀ := by
  obtain ⟨y, hy, rfl⟩ := ExposureControls.operatorR_cases pk _ hz
  have hol : y.2.r.operatorLog = w.r.operatorLog := by
    rcases hy with ⟨-, rfl⟩ | ⟨-, hy⟩
    · rfl
    · exact ExposureControls.answerR_corrupt_log pk k hy
  exact (ExposureControls.releasedIn_append _ _ _ _ _).2 (.inl (hol ▸ h))

/-- The adversary of prefix check 0 has a reachable trace with both releases. -/
theorem twoLeafZero_witness (forgery : Tsig.Forgery) :
    ∃ trace : StagedTrace C₂, Reachable (ExposureControls.twoLeafZero i₀ j₀ J₀ 0 1 m₀ m₀ forgery) trace ∧
      ReleasedIn trace.state.operatorLog i₀ 0 m₀ ∧ ReleasedIn trace.state.operatorLog i₀ 1 m₀ :=
  witness_cont (pure forgery) fun _ w z _ hz h => by
    rw [simulateQ_pure, mem_support_runW_pure] at hz
    subst hz
    exact h

/-- The adversary of prefix check 1 has a reachable trace with both releases. -/
theorem twoLeafOne_witness (k : C₂.Party) (forgery : Tsig.Forgery) :
    ∃ trace : StagedTrace C₂, Reachable (ExposureControls.twoLeafOne i₀ j₀ k J₀ 0 1 m₀ m₀ forgery) trace ∧
      ReleasedIn trace.state.operatorLog i₀ 0 m₀ ∧ ReleasedIn trace.state.operatorLog i₀ 1 m₀ :=
  witness_cont (askOperator (.corrupt k) >>= fun _ => pure forgery) fun pk w z e hz h => by
    simp only [simulateQ_bind, ExposureControls.simulateQ_askOperator, simulateQ_pure] at hz
    obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    rw [mem_support_runW_pure] at hz
    subst hz
    exact corrupt_keeps pk k w y hy e h

/-- The adversary of prefix check 2 and of `TwoLeafControl` has a reachable trace with both
releases. -/
theorem twoLeafAdversary_witness (k : C₂.Party) (forgery : Tsig.Forgery) :
    ∃ trace : StagedTrace C₂, Reachable (twoLeafAdversary i₀ j₀ k J₀ 0 1 m₀ m₀ forgery) trace ∧
      ReleasedIn trace.state.operatorLog i₀ 0 m₀ ∧ ReleasedIn trace.state.operatorLog i₀ 1 m₀ :=
  witness_cont (askOperator (.corrupt k) >>= fun _ => askOperator (.corrupt k) >>= fun _ => pure forgery)
    fun pk w z e hz h => by
      simp only [simulateQ_bind, ExposureControls.simulateQ_askOperator, simulateQ_pure] at hz
      obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
      obtain ⟨y', hy', hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
      rw [mem_support_runW_pure] at hz
      subst hz
      exact corrupt_keeps pk k _ y' hy' e (corrupt_keeps pk k w y hy e h)

end ThresholdLeanXmss.Reduction.ExposureControlsWitness
