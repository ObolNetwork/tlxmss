module

public import ThresholdLeanXmssTest.Reduction.ExposureControlsWitnessSim
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedTreeRight
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedRound2Run
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedShareCommon
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedReadSim
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedStartCore
public import ThresholdLeanXmssTest.Reduction.ExposureControlsMain

/-!
# The two-release witness: the fixed answers and the steps of `R`

- `good` answers each hash input with one value whose first 16 bytes pass `codeword?` (a fixed
  codeword digest). So the first trial of each search succeeds (`findCodeword_good`), each top
  signature exists (`tree_good`), and each commitment is one value (`commitment_good`).
- `rightRun_runSim`: a step of the simulator in `R` under the answers is `simRun` with the reads of `R`.
- `step_eval`, `LogOk`: the log of the threshold-PRF experiment in the two releases.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.ExposureControlsWitness

open OracleComp OracleSpec
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open LeanXmssStaged (RequestA AnswerA PublicKeyA StateA)
open ThresholdLeanXmss.Tprf ThresholdLeanXmss.Reduction.StagedCoupling ThresholdLeanXmss.Reduction.StagedRun
open ThresholdLeanXmss.Reduction.StagedCoupling.RunCommon
open Tsig (Point)

variable {C : Committee}

/-! ## The fixed answers -/

/-- The hash value of the witness. Its first two lanes are a codeword digest, 53 base-four digits
two. -/
def goodOut : HashOutput := BitVec.ofNat 256 (0x2aaaaaaaaaa * 2 ^ 64 + 0xaaaaaaaaaaaaaaaa)

/-- The answers of the witness, one value for each input. -/
def good : Answers := fun _ => goodOut

/-- The lanes of each hash call under `good`. -/
abbrev L₀ : Lanes4 := HashSig.ofOutputLanes goodOut

theorem codeword_good : (codeword? (halfOf 0 L₀)).isSome = true := by decide +kernel

/-- The codeword of each trial under `good`. -/
def x₀ : Vector (Fin CHAIN_LENGTH) V := (codeword? (halfOf 0 L₀)).get codeword_good

theorem codeword_x₀ : codeword? (halfOf 0 L₀) = some x₀ := (Option.some_get codeword_good).symm

theorem x₀_zero : x₀[0].val < CHAIN_LENGTH - 1 := by
  have h : (codeword? (halfOf 0 L₀)).map (fun x => decide (x[0].val < CHAIN_LENGTH - 1)) = some true := by
    decide +kernel
  rw [codeword_x₀] at h
  simpa using h

/-- The lane hash under `good`. -/
abbrev Hg : Array UInt64 → Id Lanes4 := fun x => evalWithAnswerFn good (Unforgeability.H x)

theorem Hg_eq (x : Array UInt64) : Hg x = L₀ := StartProof.evalWithAnswerFn_H good x

theorem findCodeword_good (publicParam : PublicParam) (layer : Layer) (e : UInt32) (msg : Array UInt64)
    (base : Randomizer) :
    Internal.findCodeword Hg publicParam layer e msg base 0 MAX_RANDOMIZER_TRIALS =
      some (trialRandomizer base 0, x₀) := by
  rw [show MAX_RANDOMIZER_TRIALS = 4294967295 + 1 from rfl, Internal.findCodeword, Wots.findFirst]
  have h : (hashTrials Hg (thInput publicParam (.msg layer e) msg)).codeword (trialRandomizer base 0) = some x₀ := by
    simp only [hashTrials]
    rw [Hg_eq]
    exact codeword_x₀
  rw [h]
  rfl

/-- The search under `good` succeeds at its first trial. -/
theorem search_good (st : StateA) (e : LeafIndex) (m : Message) :
    ∃ r, evalWithAnswerFn good (LeanXmssStaged.search Unforgeability.H st e m) = some (r, x₀) := by
  rw [LeanXmssStaged.search_map_monad (m' := Id) (fun {β} (x : OracleComp HashSpec β) => (evalWithAnswerFn good x : Id β))
    (fun _ => rfl) (fun x f => evalWithAnswerFn_bind good x f)]
  simp only [LeanXmssStaged.search]
  exact ⟨_, findCodeword_good _ _ _ _ _⟩

theorem signRoot_good (prf : SeedPrf Id) (sk : SecretKey) (b : ℕ) (root : Digest) :
    ∃ top, Internal.signRootWith Hg prf sk b root = .ok top := by
  simp only [Internal.signRootWith, Internal.otsSignTrials, findCodeword_good]
  exact ⟨_, rfl⟩

theorem fetch_good (prf : SeedPrf Id) (sk : SecretKey) (hc : sk.cache = []) (b : ℕ) :
    ∃ T sk', Internal.fetchTreeWith Hg prf sk b = (T, sk') ∧ ∃ top, T.top = .ok top := by
  simp only [Internal.fetchTreeWith, hc, List.find?_nil]
  exact ⟨_, _, rfl, signRoot_good _ _ _ _⟩

/-- The commitment under `good` is one value. -/
theorem commitment_good (publicParam : PublicParam) (e : LeafIndex) (seed : Digest) :
    evalWithAnswerFn good (LeanXmssStaged.commitment Unforgeability.H publicParam e seed) = halfOf 0 L₀ := by
  simp only [LeanXmssStaged.commitment, evalWithAnswerFn_bind, StartProof.evalWithAnswerFn_H]
  rfl

/-- A first tree under `good` has its top signature. -/
theorem tree_good (st : StateA) (hc : st.secretKey.cache = []) (b : Fin (2 ^ LAYER_HEIGHT)) :
    ∃ data, (evalWithAnswerFn good (LeanXmssStaged.answerA Unforgeability.H st (.tree b))).1 = some (.tree data) := by
  simp only [LeanXmssStaged.answerA, evalWithAnswerFn_bind]
  rw [fetchTreeWith_map_monad (m' := Id) (fun {β} (x : OracleComp HashSpec β) => (evalWithAnswerFn good x : Id β))
    (fun _ => rfl) (fun x f => evalWithAnswerFn_bind good x f)]
  obtain ⟨T, sk', hfetch, top, htop⟩ := fetch_good _ st.secretKey hc b.val
  rw [hfetch]
  simp only [htop, evalWithAnswerFn_bind]
  exact ⟨_, rfl⟩

/-! ## The simulator in `R` under `good` -/

theorem rightRun_simQ (next : Log C) (v : Point → Option Digest) (w : StagedRun.World C)
    (hread : ∀ x, rightRun good (simulatorOracle next (.inr x)) w = pure (v x, w)) {β : Type}
    (p : OracleComp SimulatorSpec β) :
    rightRun good (simulateQ (simulatorOracle next) p) w = (fun b => (b, w)) <$> simulateQ (simO v) p := by
  induction p using OracleComp.inductionOn with
  | pure a => simp [rightRun_pure]
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_bind, simulateQ_spec_query, simulateQ_spec_query, rightRun_bind]
    rcases t with n | x
    · rw [ReadProof.rightRun_coin]
      simp only [bind_map_left, ih, map_bind]
      rfl
    · rw [hread x]
      simp [ih, simO]

/-- A step of the simulator in `R` under `good` is `simRun` with the reads of `R`. -/
theorem rightRun_runSim {α : Type} (next : Log C) (v : Point → Option Digest) (w : StagedRun.World C)
    (hread : ∀ x, rightRun good (simulatorOracle next (.inr x)) w = pure (v x, w)) (step : SimulatorM C α) :
    rightRun good (runSim next step) w =
      (fun z => (z.1, { w with r := { w.r with sim := z.2, log := next } })) <$> simRun v step w.r.sim := by
  simp only [runSim, rightRun_bind, rightRun_get, pure_bind, rightRun_simQ next v w hread, bind_map_left,
    rightRun_modify, rightRun_pure, simRun]
  simp [map_eq_bind_pure_comp]

open Classical in
/-- The reads of `R` at the exposed points, at randomizer points with a kept opening. -/
def readsOf (next : Log C) (openings : LeafIndex → Option (Option Digest)) (x : Point) : Option Digest :=
  if next.Exposed x then
    some (match x with
      | .randomizer .bottom e => ((openings e).getD none).getD ⟨0, 0⟩
      | _ => ⟨0, 0⟩)
  else none

theorem hread_of (next : Log C) (w : StagedRun.World C)
    (hex : ∀ x, next.Exposed x → ∃ e sd, x = .randomizer .bottom e ∧ w.r.openings e = some sd) (x : Point) :
    rightRun good (simulatorOracle next (.inr x)) w = pure (readsOf next w.r.openings x, w) := by
  rw [ReadProof.rightRun_value]
  by_cases h : next.Exposed x
  · obtain ⟨e, sd, rfl, hsd⟩ := hex _ h
    simp only [h, ite_true, readsOf, readF, bind_pure_comp]
    rw [rightRun_map, rightRun_askOpening_kept good w hsd]
    simp [hsd]
  · simp [h, readsOf]

/-! ## The log of the threshold-PRF experiment -/

theorem step_eval (log : Log C) {p : C.Party} {J : C.Quorum} {x : Point} {m : Message}
    (hc : p ∉ log.corrupt) (hJ : p ∈ J.1) (hctx : log.context x = none ∨ log.context x = some m) :
    ∃ next, log.step true (.eval p J x m) = some next := by
  rcases hctx with h | h <;> exact ⟨_, by simp [Log.step, hc, hJ, h]; rfl⟩

/-- The log in the two releases. Only `i` and `j` give shares, all for `m`, and `j` only at
randomizer points with a kept opening. -/
structure LogOk (i j : C.Party) (m : Message) (log : Log C) (openings : LeafIndex → Option (Option Digest)) :
    Prop where
  corrupt : log.corrupt = ∅
  context : ∀ x, log.context x = none ∨ log.context x = some m
  queried : ∀ x ec, log.queried x ec ⊆ {i, j}
  jrnd : ∀ x ec, j ∈ log.queried x ec → ∃ e sd, x = .randomizer .bottom e ∧ openings e = some sd

variable {i j : C.Party} {m : Message} {log next : Log C} {openings : LeafIndex → Option (Option Digest)}

theorem LogOk.not_exposed (ht : C.t = 2) (h : LogOk i j m log openings) {x : Point}
    (hj : ∀ ec, j ∉ log.queried x ec) : ¬log.Exposed x := by
  rintro ⟨ec, hec⟩
  have hsub : log.queried x ec ⊆ {i} := fun q hq => by
    have := h.queried x ec hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl
    · simp
    · exact absurd hq (hj ec)
  have := Finset.card_le_card hsub
  rw [h.corrupt, Finset.empty_union] at hec
  simp at this
  omega

theorem LogOk.exposed (ht : C.t = 2) (h : LogOk i j m log openings) {x : Point} (hx : log.Exposed x) :
    ∃ e sd, x = .randomizer .bottom e ∧ openings e = some sd := by
  by_contra hne
  exact h.not_exposed ht (fun ec hj => hne (h.jrnd x ec hj)) hx

theorem exposed_of_mem (ht : C.t = 2) (hij : i ≠ j) {x : Point} (hi : i ∈ log.queried x m)
    (hj : j ∈ log.queried x m) : log.Exposed x :=
by
  refine ⟨m, ?_⟩
  rw [ht, ← Finset.card_pair hij]
  exact Finset.card_le_card (Finset.insert_subset (Finset.mem_union_right _ hi)
    (Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ hj)))

/-- A share of `p` at `x` keeps the log facts. A share of `j` needs a randomizer point with a kept
opening. -/
theorem LogOk.step {p : C.Party} {J : C.Quorum} {x : Point} (h : LogOk i j m log openings)
    (hstep : log.step true (.eval p J x m) = some next) (hp : p = i ∨ p = j)
    (hjx : p = j → ∃ e sd, x = .randomizer .bottom e ∧ openings e = some sd) : LogOk i j m next openings := by
  obtain ⟨-, hc, hq, hcx, hcy⟩ := step_eval_some hstep
  refine ⟨hc.trans h.corrupt, fun y => ?_, fun y ec => ?_, fun y ec hy => ?_⟩
  · by_cases hy : y = x
    · subst hy; exact .inr hcx
    · rw [hcy y hy]; exact h.context y
  · rw [hq]
    split_ifs
    · exact Finset.insert_subset (by rcases hp with rfl | rfl <;> simp) (h.queried x m)
    · exact h.queried y ec
  · rw [hq] at hy
    split_ifs at hy with hyx
    · obtain ⟨rfl, rfl⟩ := hyx
      rcases Finset.mem_insert.mp hy with hpj | hy
      · exact hjx hpj.symm
      · exact h.jrnd _ _ hy
    · exact h.jrnd y ec hy

theorem LogOk.withOpenings {openings' : LeafIndex → Option (Option Digest)} (h : LogOk i j m log openings)
    (ho : ∀ e sd, openings e = some sd → openings' e = some sd) : LogOk i j m log openings' :=
  ⟨h.corrupt, h.context, h.queried, fun x ec hj => by
    obtain ⟨e, sd, hx, he⟩ := h.jrnd x ec hj
    exact ⟨e, sd, hx, ho e sd he⟩⟩

theorem rightRun_operatorR (pk : PublicKeyA) (request : Tsig.Request C) (w : StagedRun.World C)
    (h : w.r.alternative = none) :
    rightRun good (operatorR pk request) w = rightRun good (answerR pk request) w >>= fun z =>
      pure (z.1, { z.2 with r := { z.2.r with operatorLog := z.2.r.operatorLog ++ [⟨request, z.1⟩] } }) := by
  simp [operatorR, rightRun_bind, rightRun_get, h, rightRun_map, rightRun_modify]

end ThresholdLeanXmss.Reduction.ExposureControlsWitness
