module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.ShadowGame

/-!
# The marked run of the reduction

The marked run is a copy of the run of `R A` for the proofs. It is no part of `R`. Each arm of
`readF` with no value of the staged signer sets the bit `usedReadDefault`. `ReadFDefined C` says
that no reachable run sets the bit.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open EthLib.Cryptography.SufCma (randomOracleModel runIn)
open LeanXmssStaged (RequestA AnswerA PublicKeyA StateA schemeA)
open ThresholdLeanXmss.Tprf
open Tsig (Point OperatorSpec)

variable {C : Committee}

/-! ## The monad and the bit -/

/-- The monad of the marked run. The bit `usedReadDefault` is above the state of the reduction. -/
abbrev MarkedM (C : Committee) := StateT Bool (RM C)

/-- A step of the reduction in the marked run. It keeps the bit. -/
def keep {α : Type} (step : RM C α) : MarkedM C α := StateT.lift step

/-- The value zero of `readF` at a point with no value of the staged signer. It sets the bit. A
digest zero of the staged signer does not set the bit. -/
def readDefault : MarkedM C Digest := do
  modifyThe Bool fun _ => true
  pure ⟨0, 0⟩

/-! ## The copy of the run -/

/-- `readF` with each arm with no value through `readDefault`, also the `none` that `getD`
hides. -/
def readFMarked : Point → MarkedM C Digest
  | .randomizer .bottom e => do
      match ← keep (askOpening e) with
      | some seed => pure seed
      | none => readDefault
  | .chain .bottom e l mu => do
      let st ← keep (get : RM C (RState C))
      match st.finds e, st.trees (Tsig.treeOf e) with
      | some (some (_, codeword)), some (some (tree, _)) =>
          if codeword[l] = mu ∧ mu.val < CHAIN_LENGTH - 1 then do
            match ← keep (askSign e) with
            | some signature =>
                pure (Tsig.unmask tree.cpk[Tsig.keyOf e][l] mu signature.bottom.chainValues[l])
            | none => readDefault
          else readDefault
      | _, _ => readDefault
  | _ => readDefault

open Classical in
/-- `simulatorOracle` with `readFMarked`. -/
def simulatorOracleMarked (log : Log C) : QueryImpl SimulatorSpec (MarkedM C)
  | .inl n => keep (simulatorOracle log (.inl n))
  | .inr x => if log.Exposed x then some <$> readFMarked x else pure none

/-- `runSim` with `simulatorOracleMarked`. -/
def runSimMarked {α : Type} (log : Log C) (step : StateT (SimulatorState C) (OracleComp SimulatorSpec) α) :
    MarkedM C α := do
  let (a, sim) ← simulateQ (simulatorOracleMarked log) (step.run (← keep (get : RM C (RState C))).sim)
  keep (modify fun st => { st with sim := sim, log := log })
  pure a

/-- `evalR` with `runSimMarked`. -/
def evalRMarked (i : C.Party) (J : C.Quorum) (x : Point) (ec : Message) : MarkedM C (Option Digest) := do
  match (← keep (get : RM C (RState C))).log.step true (.eval i J x ec) with
  | none => pure none
  | some next => some <$> runSimMarked next ((simulator C).eval i J x ec)

/-- `answerR` with `runSimMarked` and `evalRMarked`. -/
def answerRMarked (pk : PublicKeyA) : (request : Tsig.Request C) → MarkedM C (OperatorSpec C request)
  | .corrupt i => do
      match (← keep (get : RM C (RState C))).log.step true (.corrupt i) with
      | none => pure none
      | some next => do
          let keys ← runSimMarked next ((simulator C).corrupt i)
          pure (some (keys.withParam pk.publicKey.publicParam))
  | .tree b => keep (treeR pk b)
  | .round1 i J leafIndex message => do
      let st ← keep (get : RM C (RState C))
      if i ∈ st.log.corrupt ∨ i ∉ J.1 ∨ (st.bound leafIndex).any (· ≠ message) then pure none else do
        keep (modify fun st => { st with bound := Function.update st.bound leafIndex (some message) })
        let _ ← keep (askOpening leafIndex)
        evalRMarked i J (.randomizer .bottom leafIndex) message
  | .round2 i J leafIndex message parts => do
      let st ← keep (get : RM C (RState C))
      if i ∈ st.log.corrupt ∨ i ∉ J.1 ∨ st.bound leafIndex ≠ some message then pure none else do
        let some (tree, _) ← keep (treeR pk (Tsig.treeOf leafIndex)) | pure none
        let some own ← evalRMarked i J (.randomizer .bottom leafIndex) message | pure none
        let combined := Tsig.combine J (Function.update parts i own)
        let c ← keep (commitmentR pk.publicKey.publicParam leafIndex combined)
        if c ≠ tree.commitments[Tsig.keyOf leafIndex] then pure none else do
          let some seed ← keep (askOpening leafIndex) | pure none
          if combined ≠ seed then do
            keep (modify fun st => { st with alternative := some (leafIndex, combined) })
            pure none
          else do
            let some (_, codeword) ← keep (askFind leafIndex) | pure none
            keep (modify fun st =>
              { st with released := Function.update st.released leafIndex (insert i (st.released leafIndex)) })
            let values ← ofFnInOrder V fun l =>
              if codeword[l].val < CHAIN_LENGTH - 1 then evalRMarked i J (.chain .bottom leafIndex l codeword[l]) message
              else pure none
            pure (some values)

/-- `operatorR` with `answerRMarked`. -/
def operatorRMarked (pk : PublicKeyA) : QueryImpl (OperatorSpec C) (MarkedM C) :=
  fun request => do
    let answer ← if (← keep (get : RM C (RState C))).alternative.isSome then pure (refused request)
      else answerRMarked pk request
    keep (modify fun st => { st with operatorLog := st.operatorLog ++ [⟨request, answer⟩] })
    pure answer

/-- `ownR` with `runSimMarked` for a tagged hash call. -/
def ownRMarked : QueryImpl (unifSpec + HashSpec) (MarkedM C)
  | .inl n => keep (ownR (.inl n))
  | .inr input =>
      if Tagged input then do runSimMarked (← keep (get : RM C (RState C))).log ((simulator C).hash input)
      else keep (ownR (.inr input))

/-- The marked run. It is `runR` with the bit `usedReadDefault` beside the forgery. -/
def runRMarked (A : Tsig.Adversary HashSpec C) (pk : PublicKeyA) :
    OracleComp StagedSpec ((Tsig.Forgery × Bool) × RState C) := do
  let sim ← (liftM (simulator C).init : OracleComp StagedSpec _)
  let run : MarkedM C Tsig.Forgery :=
    simulateQ (ownRMarked (C := C) + operatorRMarked (C := C) pk) (A.main (publicOutput pk))
  (run.run false).run (RState.init sim)

/-! ## The erasure of the bit -/

/-- A marked step with the bit dropped is a step of the reduction, from each value of the bit. -/
def Erases {α : Type} (marked : MarkedM C α) (plain : RM C α) : Prop :=
  ∀ bit, Prod.fst <$> marked.run bit = plain

theorem Erases.pure {α : Type} (a : α) : Erases (C := C) (Pure.pure a) (Pure.pure a) := fun _ => by simp

theorem Erases.keep {α : Type} (step : RM C α) : Erases (keep step) step := fun _ => by
  simp [Reduction.keep]

theorem Erases.bind {α β : Type} {x : MarkedM C α} {x' : RM C α} {f : α → MarkedM C β} {f' : α → RM C β}
    (hx : Erases x x') (hf : ∀ a, Erases (f a) (f' a)) : Erases (x >>= f) (x' >>= f') := fun bit => by
  rw [← hx bit, StateT.run_bind, map_bind, bind_map_left]
  exact bind_congr fun p => hf p.1 p.2

theorem Erases.map {α β : Type} (g : α → β) {x : MarkedM C α} {x' : RM C α} (hx : Erases x x') :
    Erases (g <$> x) (g <$> x') := fun bit => by
  rw [← hx bit]
  simp

theorem Erases.ite {α : Type} (c : Prop) [Decidable c] {x y : MarkedM C α} {x' y' : RM C α}
    (hx : Erases x x') (hy : Erases y y') : Erases (if c then x else y) (if c then x' else y') := by
  split_ifs
  · exact hx
  · exact hy

theorem erases_readDefault : Erases (C := C) readDefault (Pure.pure ⟨0, 0⟩) := fun _ => by
  simp [readDefault]

theorem Erases.simulateQ {ι : Type} {spec : OracleSpec ι} {implMarked : QueryImpl spec (MarkedM C)}
    {impl : QueryImpl spec (RM C)} (h : ∀ t, Erases (implMarked t) (impl t)) {α : Type} (oa : OracleComp spec α) :
    Erases (simulateQ implMarked oa) (simulateQ impl oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simpa using Erases.pure a
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
    exact Erases.bind (h t) ih

theorem Erases.ofFnInOrder {α : Type} : ∀ (n : ℕ) {f : Fin n → MarkedM C α} {f' : Fin n → RM C α},
    (∀ i, Erases (f i) (f' i)) → Erases (ofFnInOrder n f) (ofFnInOrder n f')
  | 0, _, _, _ => Erases.pure _
  | n + 1, f, f', h => by
      rw [HashSig.ofFnInOrder_succ, HashSig.ofFnInOrder_succ]
      exact Erases.bind (h 0) fun _ => Erases.bind (Erases.ofFnInOrder n fun i => h i.succ) fun _ => Erases.pure _

theorem erases_readF (x : Point) : Erases (C := C) (readFMarked x) (readF x) := by
  rcases x with ⟨layer, e, l, mu⟩ | ⟨layer, e⟩ <;> cases layer
  · simp only [readFMarked, readF]
    refine Erases.bind (Erases.keep _) fun st => ?_
    generalize st.finds e = found
    generalize st.trees (Tsig.treeOf e) = tree
    rcases found with _ | _ | ⟨_, codeword⟩ <;> rcases tree with _ | _ | ⟨tree, _⟩ <;>
      try exact erases_readDefault
    dsimp only
    split_ifs
    · refine Erases.bind (Erases.keep _) fun signature => ?_
      cases signature
      · exact erases_readDefault
      · exact Erases.pure _
    · exact erases_readDefault
  · exact erases_readDefault
  · simp only [readFMarked, readF]
    refine Erases.bind (Erases.keep _) fun seed => ?_
    cases seed
    · exact erases_readDefault
    · exact Erases.pure _
  · exact erases_readDefault

theorem erases_runSim {α : Type} (log : Log C) (step : StateT (SimulatorState C) (OracleComp SimulatorSpec) α) :
    Erases (runSimMarked log step) (runSim log step) := by
  unfold runSimMarked runSim
  refine Erases.bind (Erases.keep _) fun st => Erases.bind (Erases.simulateQ (fun t => ?_) _) fun p =>
    Erases.bind (Erases.keep _) fun _ => Erases.pure _
  rcases t with n | x
  · exact Erases.keep _
  · simp only [simulatorOracleMarked, simulatorOracle]
    split_ifs
    · exact Erases.map _ (erases_readF x)
    · exact Erases.pure _

theorem erases_evalR (i : C.Party) (J : C.Quorum) (x : Point) (ec : Message) :
    Erases (evalRMarked i J x ec) (evalR i J x ec) := by
  unfold evalRMarked evalR
  refine Erases.bind (Erases.keep _) fun st => ?_
  generalize st.log.step true (.eval i J x ec) = next
  cases next
  · exact Erases.pure _
  · exact Erases.map _ (erases_runSim _ _)

theorem erases_answerR (pk : PublicKeyA) (request : Tsig.Request C) :
    Erases (answerRMarked pk request) (answerR pk request) := by
  cases request with
  | corrupt i =>
      simp only [answerRMarked, answerR]
      refine Erases.bind (Erases.keep _) fun st => ?_
      generalize st.log.step true (.corrupt i) = next
      cases next
      · exact Erases.pure _
      · exact Erases.bind (erases_runSim _ _) fun _ => Erases.pure _
  | tree b => exact Erases.keep _
  | round1 i J leafIndex message =>
      simp only [answerRMarked, answerR]
      refine Erases.bind (Erases.keep _) fun st => ?_
      exact Erases.ite _ (Erases.pure _)
        (Erases.bind (Erases.keep _) fun _ => Erases.bind (Erases.keep _) fun _ => erases_evalR _ _ _ _)
  | round2 i J leafIndex message parts =>
      simp only [answerRMarked, answerR]
      refine Erases.bind (Erases.keep _) fun st => ?_
      split_ifs
      · exact Erases.pure _
      refine Erases.bind (Erases.keep _) fun tree => ?_
      rcases tree with _ | ⟨tree, _⟩
      · exact Erases.pure _
      refine Erases.bind (erases_evalR _ _ _ _) fun own => ?_
      rcases own with _ | own
      · exact Erases.pure _
      refine Erases.bind (Erases.keep _) fun c => ?_
      split_ifs
      · exact Erases.pure _
      refine Erases.bind (Erases.keep _) fun seed => ?_
      rcases seed with _ | seed
      · exact Erases.pure _
      dsimp only
      split_ifs
      · exact Erases.bind (Erases.keep _) fun _ => Erases.pure _
      refine Erases.bind (Erases.keep _) fun found => ?_
      rcases found with _ | ⟨_, codeword⟩
      · exact Erases.pure _
      refine Erases.bind (Erases.keep _) fun _ => Erases.bind (Erases.ofFnInOrder _ fun l => ?_) fun _ => Erases.pure _
      split_ifs
      · exact erases_evalR _ _ _ _
      · exact Erases.pure _

theorem erases_operatorR (pk : PublicKeyA) (request : Tsig.Request C) :
    Erases (operatorRMarked pk request) (operatorR pk request) := by
  unfold operatorRMarked operatorR
  refine Erases.bind (Erases.keep _) fun st => ?_
  dsimp only
  split_ifs
  · exact Erases.bind (Erases.pure _) fun _ => Erases.bind (Erases.keep _) fun _ => Erases.pure _
  · exact Erases.bind (erases_answerR pk request) fun _ => Erases.bind (Erases.keep _) fun _ => Erases.pure _

theorem erases_ownR (t : (unifSpec + HashSpec).Domain) : Erases (C := C) (ownRMarked t) (ownR t) := by
  rcases t with n | input
  · exact Erases.keep _
  · simp only [ownRMarked]
    split_ifs with h
    · simp only [ownR, h, ite_true]
      exact Erases.bind (Erases.keep _) fun _ => erases_runSim _ _
    · exact Erases.keep _

/-- No decision reads the bit, so the marked run with the bit dropped is `runR`. -/
theorem runRMarked_erase (A : Tsig.Adversary HashSpec C) (pk : PublicKeyA) :
    (fun x => (x.1.1, x.2)) <$> runRMarked A pk = runR A pk := by
  unfold runRMarked runR
  rw [map_bind]
  refine bind_congr fun sim => ?_
  have h := Erases.simulateQ (C := C) (implMarked := ownRMarked (C := C) + operatorRMarked (C := C) pk)
    (impl := ownR (C := C) + operatorR (C := C) pk)
    (fun t => by
      intro bit
      rcases t with t | request
      · exact erases_ownR t bit
      · exact erases_operatorR pk request bit) (A.main (publicOutput pk)) false
  dsimp only
  rw [← h, StateT.run_map]

/-! ## The marked run in the staged game -/

/-- A run of the staged game with the marked run of `R A`. -/
structure MarkedTrace (C : Committee) where
  trace : StagedTrace C
  /-- A read of `f` took an arm with no value of the staged signer. -/
  usedReadDefault : Bool

/-- `stagedShadow A` with the marked run. -/
def stagedShadowMarked (A : Tsig.Adversary HashSpec C) : OracleComp (unifSpec + HashSpec) (MarkedTrace C) := do
  let keys ← schemeA.keyGen
  let x ← ((simulateQ (QueryImpl.ofLift (unifSpec + HashSpec)
      (StateT StateA (WriterT (QueryLog (SufCma.SigningSpec RequestA AnswerA)) (OracleComp (unifSpec + HashSpec)))) +
    SufCma.signingOracle schemeA) (runRMarked A keys.1)).run keys.2).run
  let output := outputR (x.1.1.1.1, x.1.1.2)
  let verified ← schemeA.verify keys.1 output.message output.signature
  let canonical ← (liftM (Internal.signWithTrials Unforgeability.H (x.1.2.key.prf Unforgeability.H) x.1.2.secretKey
    x.1.1.1.1.signature.leafIndex x.1.1.1.1.message (hashTrials Unforgeability.H)) : OracleComp (unifSpec + HashSpec) _)
  pure ⟨⟨keys.1, x.1.1.1.1, x.1.1.2, x.2, verified, canonical.1.toOption⟩, x.1.1.1.2⟩

/-- A marked run of the staged game that has a positive chance. -/
def MarkedReachable (A : Tsig.Adversary HashSpec C) (tr : MarkedTrace C) : Prop :=
  tr ∈ support (runIn (randomOracleModel HashSpec) (stagedShadowMarked A))

/-- Each read of `f` has a value of the staged signer. No reachable run with the staged signer
`schemeA` and the random oracle takes an arm of `readF` with no value. -/
def ReadFDefined (C : Committee) : Prop :=
  ∀ (A : Tsig.Adversary HashSpec C) (tr : MarkedTrace C),
    MarkedReachable A tr → tr.usedReadDefault = false

/-- The marked run of the staged game with the bit dropped is `stagedShadow A`. -/
def MarkedErasure (C : Committee) : Prop :=
  ∀ A : Tsig.Adversary HashSpec C, MarkedTrace.trace <$> stagedShadowMarked A = stagedShadow A

/-- The erasure holds. -/
theorem markedErasure : MarkedErasure C := by
  intro A
  unfold stagedShadowMarked stagedShadow
  simp only [← runRMarked_erase, simulateQ_map, StateT.run_map, WriterT.run_map, map_bind, bind_map_left, map_pure]

/-- The reachable runs are the reachable marked runs with the bit dropped. -/
theorem reachable_iff_marked (A : Tsig.Adversary HashSpec C) (trace : StagedTrace C) :
    Reachable A trace ↔ ∃ bit, MarkedReachable A ⟨trace, bit⟩ := by
  unfold Reachable
  rw [← markedErasure A, runIn_map, support_map]
  exact ⟨fun ⟨tr, htr, heq⟩ => ⟨tr.usedReadDefault, heq ▸ htr⟩, fun ⟨bit, h⟩ => ⟨_, h, rfl⟩⟩

end ThresholdLeanXmss.Reduction
