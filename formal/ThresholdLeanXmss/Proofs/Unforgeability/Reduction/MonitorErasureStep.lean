module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.MonitorErasureCore

/-!
# One step of `D` with and with no monitor

The plain code of `D` and the code of `D` with the monitor run on one joint state. It is the state
of the operators and the state of the ideal experiment. Up to the stop, a step with the monitor
puts on each event with no stop at most the mass of the plain step.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.MonitorErasureProof

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open ThresholdLeanXmss.Tprf
open Tsig (Point PublicOutput OperatorSpec SignerState Dealer)

-- Unfolding the tree height would build the whole tree.
attribute [local irreducible] LAYER_HEIGHT

variable {C : Committee}

/-! ## The two handlers -/

/-- The plain operators of `D` with the log in the state. -/
def plainOperator (publicParam : PublicParam) : QueryImpl (OperatorSpec C) (MonitorM C) :=
  fun request => do
    let answer ← answerPlain publicParam request
    modify fun st => { st with log := st.log ++ [⟨request, answer⟩] }
    pure answer

/-- The final check of `D` as one more oracle. -/
abbrev CheckSpec := Tsig.Forgery →ₒ Bool

/-- The oracles of an adversary and the final check. -/
abbrev ExtSpec (C : Committee) := AdversarySpec C + CheckSpec

/-- `checkD` as one step. It is irreducible, so that no proof on a run unfolds the check. -/
@[irreducible] def checkStep (dealer : Dealer C) (forgery : Tsig.Forgery) (log : QueryLog (OperatorSpec C)) :
    OracleComp (DistinguisherSpec C) Bool :=
  checkD ⟨dealer, forgery, log⟩

theorem checkStep_eq (dealer : Dealer C) (forgery : Tsig.Forgery) (log : QueryLog (OperatorSpec C)) :
    checkStep dealer forgery log = checkD ⟨dealer, forgery, log⟩ := by
  unfold checkStep
  rfl

/-- `checkD` on the log of the state. -/
def checkOracle (dealer : Dealer C) : QueryImpl CheckSpec (MonitorM C) :=
  fun forgery => do
    let st ← get
    checkStep dealer forgery st.log

/-- The code of `D` with the monitor and the check. -/
def monImpl (publicParam : PublicParam) (dealer : Dealer C) : QueryImpl (ExtSpec C) (MonitorM C) :=
  (ownMonitored (C := C) + operatorMonitored (C := C) publicParam) + checkOracle dealer

/-- The plain code of `D` and the check. -/
def plainImpl (publicParam : PublicParam) (dealer : Dealer C) : QueryImpl (ExtSpec C) (MonitorM C) :=
  (ownMonitored (C := C) + plainOperator (C := C) publicParam) + checkOracle dealer

/-- The state of the operators and of the ideal experiment. -/
abbrev JointState (C : Committee) := MonitorState C × FullState C

/-- A handler of `D` in the ideal experiment, as one handler on the joint state. -/
def flat (impl : QueryImpl (ExtSpec C) (MonitorM C)) : QueryImpl (ExtSpec C) (StateT (JointState C) ProbComp) :=
  (full.mapStateTBase impl).flattenStateT

theorem flat_apply_run (impl : QueryImpl (ExtSpec C) (MonitorM C)) (t : (ExtSpec C).Domain) (ms : MonitorState C)
    (s : FullState C) :
    (flat impl t).run (ms, s) = (fun y => (y.1.1, (y.1.2, y.2))) <$> (simulateQ full ((impl t).run ms)).run s :=
  rfl

/-- Each built bottom tree has a table value at each randomizer point of its keys. -/
def TreesFilled (signer : SignerState C) (s : FullState C) : Prop :=
  ∀ b tree, signer.trees b = some tree → ∀ k, Filled (.randomizer .bottom (Tsig.bottomKey b k)) s

/-- The invariant of the run with the monitor. -/
def Inv (z : JointState C) : Prop := z.1.signer.dealer.seeds = valueSeeds C ∧ TreesFilled z.1.signer z.2

/-- The stop of the monitor. -/
def Bad (z : JointState C) : Prop := z.1.stop.isSome = true

theorem TreesFilled.mono {signer : SignerState C} {s s' : FullState C} (h : TreesFilled signer s)
    (h' : Extends (tableOf s) (tableOf s')) : TreesFilled signer s' :=
  fun b tree hb k => (h b tree hb k).mono h'

/-! ## The bottom tree

The read of the monitor is a table hit, because the bottom tree reads `f` at each randomizer point
of its keys (`bottomTree_fills`). -/

theorem bottomOnce_facts (signer : SignerState C) (b : Fin (2 ^ LAYER_HEIGHT)) (s : FullState C)
    (hseeds : signer.dealer.seeds = valueSeeds C) (hfilled : TreesFilled signer s) :
    ∀ w ∈ support ((simulateQ full (Tsig.bottomOnce (hashD C) signer b)).run s),
      w.1.2.trees b = some w.1.1 ∧ TreesFilled w.1.2 w.2 ∧ w.1.2.dealer = signer.dealer ∧
        w.1.2.corrupt = signer.corrupt ∧ w.1.2.bound = signer.bound := by
  intro w hw
  unfold Tsig.bottomOnce at hw
  split at hw
  · rename_i tree htree
    rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact ⟨htree, hfilled, rfl, rfl, rfl⟩
  · rename_i htree
    obtain ⟨y, hy, hw⟩ := mem_full_bind hw
    rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw
    subst hw
    refine ⟨by simp, fun b' tree hb' k => ?_, rfl, rfl, rfl⟩
    by_cases hb : b' = b
    · subst hb
      rw [hseeds] at hy
      exact bottomTree_fills _ _ _ s y hy k
    · change Function.update signer.trees b (some y.1) b' = some tree at hb'
      rw [Function.update_of_ne hb] at hb'
      exact (hfilled b' tree hb' k).mono (full_extends _ s y hy)

/-! ## Round 2: the guard, the commitment hash and its replay -/

theorem answerMonitored_round2_refused (publicParam : PublicParam) (i : C.Party) (J : C.Quorum)
    (leafIndex : LeafIndex) (message : Message) (parts : C.Party → Digest) (ms : MonitorState C)
    (hg : i ∈ ms.signer.corrupt ∨ i ∉ J.1 ∨ ms.signer.bound leafIndex ≠ some message) :
    (answerMonitored publicParam (.round2 i J leafIndex message parts)).run ms =
      (pure (none, ms) : OracleComp (DistinguisherSpec C)
        (OperatorSpec C (.round2 i J leafIndex message parts) × MonitorState C)) := by
  simp [answerMonitored, hg]
  rfl

theorem answerPlain_round2_refused (publicParam : PublicParam) (i : C.Party) (J : C.Quorum)
    (leafIndex : LeafIndex) (message : Message) (parts : C.Party → Digest) (ms : MonitorState C)
    (hg : i ∈ ms.signer.corrupt ∨ i ∉ J.1 ∨ ms.signer.bound leafIndex ≠ some message) :
    (answerPlain publicParam (.round2 i J leafIndex message parts)).run ms =
      (pure (none, ms) : OracleComp (DistinguisherSpec C)
        (OperatorSpec C (.round2 i J leafIndex message parts) × MonitorState C)) := by
  simp [answerPlain, answerWith, hg]

/-- The input of the commitment hash. -/
def commitInput (publicParam : PublicParam) (e : UInt32) (ρ : Digest) : Array UInt64 :=
  #[publicParam.lo, publicParam.hi, (Tsig.tweak 7 1 (layerHi .bottom 0) e).lo, (Tsig.tweak 7 1 (layerHi .bottom 0) e).hi,
    ρ.lo, ρ.hi, 0, 0]

theorem commitment_hashD (publicParam : PublicParam) (e : UInt32) (ρ : Digest) :
    Tsig.commitment (hashD C) publicParam e ρ =
      (liftM ((DistinguisherSpec C).query (.inl (.inr (Hash.Keccak.lanesBytes (commitInput publicParam e ρ))))) :
        OracleComp (DistinguisherSpec C) _) >>= fun u => pure (halfOf 0 (HashSig.ofOutputLanes u)) := by
  rw [Tsig.commitment, hashD_lanes, bind_map_left]
  rfl

theorem commitInput_untagged (publicParam : PublicParam) (e : UInt32) (ρ : Digest) :
    ¬Tagged (Hash.Keccak.lanesBytes (commitInput publicParam e ρ)) :=
  not_tagged_of_lane3 _ (by unfold commitInput; rfl)

theorem signRound2With_split {m : Type → Type} [Monad m] [LawfulMonad m] (hash : Tsig.Hash C m)
    (share : Point → m Digest) (publicParam : PublicParam) (J : C.Quorum) (c : Digest) (e : UInt32)
    (message : Message) :
    ∃ K : (C.Party → Digest) → Digest → m (Option (Vector (Option Digest) V)), ∀ parts,
      signRound2With hash share publicParam J c e message parts =
        Tsig.commitment hash publicParam e (Tsig.combine J parts) >>= K parts :=
  ⟨_, fun parts => by simp only [signRound2With, Tsig.signCodeword, bind_assoc]; rfl⟩

theorem randomOracle_cached {bytes : HashSig.HashInput} {c : HashSpec.QueryCache} :
    ∀ z ∈ support ((HashSpec.randomOracle bytes).run c), z.2 bytes = some z.1 := by
  intro z hz
  rw [randomOracle.run_eq] at hz
  cases hc : c bytes with
  | some u =>
      rw [hc, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact hc
  | none =>
      rw [hc, mem_support_bind_iff] at hz
      obtain ⟨u, -, hz⟩ := hz
      rw [support_pure, Set.mem_singleton_iff] at hz
      subst hz
      simp

theorem randomOracle_hit {bytes : HashSig.HashInput} {c : HashSpec.QueryCache} {u : HashSpec.Range bytes}
    (h : c bytes = some u) : (HashSpec.randomOracle bytes).run c = pure (u, c) := by
  rw [randomOracle.run_eq, h]

theorem full_commitment (publicParam : PublicParam) (e : UInt32) (ρ : Digest) (st : IdealState C)
    (c : HashSpec.QueryCache) :
    (simulateQ full (Tsig.commitment (hashD C) publicParam e ρ)).run (st, c) =
      (fun z => (halfOf 0 (HashSig.ofOutputLanes z.1), (st, z.2))) <$>
        (HashSpec.randomOracle (Hash.Keccak.lanesBytes (commitInput publicParam e ρ))).run c := by
  rw [commitment_hashD, simulateQ_bind, StateT.run_bind, full_query, full_untagged (commitInput_untagged _ _ _)]
  simp [map_eq_bind_pure_comp]

/-- With the commitment hash in the cache, the commitment of `signRound2With` is a cache hit. The
commitment hash of the monitor is the first hash call of `signRound2With`, so the random oracle
replays it. -/
theorem replay_tail {γ : Type} (publicParam : PublicParam) (e : UInt32) (ρ : Digest)
    (K : Digest → OracleComp (DistinguisherSpec C) γ) (ms : MonitorState C) (st : IdealState C)
    (c : HashSpec.QueryCache) {u : HashSpec.Range (Hash.Keccak.lanesBytes (commitInput publicParam e ρ))}
    (hc : c (Hash.Keccak.lanesBytes (commitInput publicParam e ρ)) = some u) :
    (simulateQ full ((liftM (Tsig.commitment (hashD C) publicParam e ρ >>= K) : MonitorM C γ).run ms)).run (st, c) =
      (simulateQ full (K (halfOf 0 (HashSig.ofOutputLanes u)))).run (st, c) >>= fun x => pure ((x.1, ms), x.2) := by
  simp only [StateT.run_monadLift, monadLift_self, bind_assoc, simulateQ_bind, StateT.run_bind, full_commitment,
    randomOracle_hit hc, map_pure, pure_bind, simulateQ_pure, StateT.run_pure]

/-! ## Round 2 -/

theorem answer_dominated (publicParam : PublicParam) (request : Tsig.Request C) (ms : MonitorState C)
    (s : FullState C) (hinv : Inv (ms, s))
    (Q : (OperatorSpec C request × MonitorState C) × FullState C → Prop) :
    Pr{let y ← (simulateQ full ((answerMonitored publicParam request).run ms)).run s}[Q y ∧ y.1.2.stop = none] ≤
      Pr{let y ← (simulateQ full ((answerPlain publicParam request).run ms)).run s}[Q y] := by
  cases request with
  | corrupt i => exact prEvent_mono _ _ _ fun _ h => h.1
  | tree b => exact prEvent_mono _ _ _ fun _ h => h.1
  | round1 i J leafIndex message => exact prEvent_mono _ _ _ fun _ h => h.1
  | round2 i J leafIndex message parts =>
      by_cases hg : i ∈ ms.signer.corrupt ∨ i ∉ J.1 ∨ ms.signer.bound leafIndex ≠ some message
      · rw [answerMonitored_round2_refused _ _ _ _ _ _ _ hg, answerPlain_round2_refused _ _ _ _ _ _ _ hg]
        exact prEvent_mono _ _ _ fun _ h => h.1
      simp only [answerMonitored, answerPlain, answerWith, StateT.run_bind, StateT.run_get, pure_bind]
      simp only [hg, ite_false, StateT.run_bind, StateT.run_monadLift, bind_assoc, pure_bind, StateT.run_modify,
        simulateQ_bind, StateT.run_bind, monadLift_self]
      refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun w hw => ?_
      obtain ⟨htree, hfilled, -, -, -⟩ := bottomOnce_facts _ _ s hinv.1 hinv.2 w hw
      obtain ⟨⟨tree, sg⟩, s₁⟩ := w
      cases tree with
      | none =>
          refine le_trans (prEvent_mono _ _ _ fun _ h => h.1) (le_of_eq ?_)
          rfl
      | some tree =>
          have hfill : Filled (.randomizer .bottom leafIndex) s₁ := by
            have := hfilled _ _ htree (Tsig.keyOf leafIndex)
            rwa [Tsig.bottomKey_treeOf_keyOf] at this
          obtain ⟨K, hK⟩ := signRound2With_split (hashD C) (fun x => shareD i J x message) sg.dealer.publicParam J
            tree.commitments[Tsig.keyOf leafIndex] leafIndex message
          dsimp only
          simp only [hK, StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind,
            simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure]
          refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun w hw => ?_
          have hfill₂ := hfill.mono (full_extends _ _ w hw)
          obtain ⟨own, st₂, c₂⟩ := w
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hfill₂
          dsimp only
          rw [full_commitment, bind_map_left, bind_map_left]
          refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun z hz => ?_
          have hc₃ := randomOracle_cached z hz
          rw [full_value_hit (s := (st₂, z.2)) (v := v) hv, pure_bind]
          dsimp only
          by_cases halt : isAlternative tree.commitments[Tsig.keyOf leafIndex] (halfOf 0 (HashSig.ofOutputLanes z.1))
              (Tsig.combine J (Function.update parts i own)) v = true
          · simp only [halt]
            refine le_trans (le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun y hy hy' => ?_)) zero_le
            simp at hy
            subst hy
            simp at hy'
          · simp only [halt, Bool.false_eq_true, ↓reduceIte]
            refine le_trans (prEvent_mono _ _ _ fun _ h => h.1) (le_of_eq ?_)
            exact congrArg (fun m => Pr{let x ← m}[Q x]) (replay_tail _ _ _ _ _ st₂ z.2 hc₃)

/-! ## One step of the run -/

theorem operatorMonitored_run (publicParam : PublicParam) (request : Tsig.Request C) (ms : MonitorState C)
    (h : ms.stop = none) :
    (operatorMonitored publicParam request).run ms = (answerMonitored publicParam request).run ms >>= fun p =>
      pure (p.1, { p.2 with log := p.2.log ++ [⟨request, p.1⟩] }) := by
  simp [operatorMonitored, h]

theorem plainOperator_run (publicParam : PublicParam) (request : Tsig.Request C) (ms : MonitorState C) :
    (plainOperator publicParam request).run ms = (answerPlain publicParam request).run ms >>= fun p =>
      pure (p.1, { p.2 with log := p.2.log ++ [⟨request, p.1⟩] }) := by
  simp [plainOperator]

/-- Up to the stop, the step with the monitor is dominated by the plain step. -/
theorem dominated (publicParam : PublicParam) (dealer : Dealer C) :
    QueryImpl.DominatedUntilBad (flat (monImpl publicParam dealer)) (flat (plainImpl publicParam dealer)) id Inv Bad := by
  rintro ((q | request) | forgery) ⟨ms, s⟩ hinv hbad Q
  · exact prEvent_mono _ _ _ fun _ h => h.1
  · have hstop : ms.stop = none := by simpa [Bad] using hbad
    change Pr{let z ← (flat (monImpl publicParam dealer) (.inl (.inr request))).run (ms, s)}[Q (z.1, z.2) ∧ ¬Bad z.2] ≤
      Pr{let z ← (flat (plainImpl publicParam dealer) (.inl (.inr request))).run (ms, s)}[Q z]
    rw [flat_apply_run, flat_apply_run]
    change Pr{let z ← _ <$> (simulateQ full ((operatorMonitored publicParam request).run ms)).run s}[_] ≤
      Pr{let z ← _ <$> (simulateQ full ((plainOperator publicParam request).run ms)).run s}[_]
    rw [operatorMonitored_run _ _ _ hstop, plainOperator_run, simulateQ_bind, StateT.run_bind, simulateQ_bind,
      StateT.run_bind, prEvent_map, prEvent_map]
    simp only [simulateQ_pure, StateT.run_pure, ← bind_pure_comp, bind_assoc, pure_bind]
    have key := answer_dominated publicParam request ms s hinv (fun x =>
      Q (x.1.1, { signer := x.1.2.signer, log := x.1.2.log ++ [⟨request, x.1.1⟩], stop := x.1.2.stop }, x.2))
    simp only [← bind_pure_comp] at key
    convert key using 4 with x
    simp [Bad]
  · exact prEvent_mono _ _ _ fun _ h => h.1

end ThresholdLeanXmss.Reduction.MonitorErasureProof
