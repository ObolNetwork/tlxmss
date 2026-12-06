module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.CheckForm
public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.CheckTiming

/-!
# The head and tail of the check

On a nonempty batch, the check runs the slice and halving steps of its head before the final
product test in its tail.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} {P : Type}

section Head

variable [Field E] [Algebra Bit E] (hash : Hash C (OracleComp (unifSpec + hs))) (K : Constants C E)
  (ctx : Context C) (buildingBlocks : CheckBuildingBlocks hs C E RealSpec)

/-- **Head of the check.** The first coin precedes the slice and halving steps. The first slice
reshare also compares the views. -/
def checkHead (tuples : List (Tuple C)) : RunM hs C E RealSpec ((ℕ → E) × (ℕ → E) × E) := do
  let count := (tuples.map (·.count)).sum
  let τ ← buildingBlocks.coin (coins count + Nat.clog 2 (viewBitsOf count))
  StateT.lift (require (∀ b < sliceBits, τ.getD b 0 ≠ 0))
  let p ← (List.range sliceBits).foldlM (sliceStep hash K ctx buildingBlocks τ count)
    ((fun T k => wordWeightOf K τ count k * liftedPart tuples (·.x) T k : Shares C E),
      liftedPart tuples (·.y), conv K ctx (claimOf K τ count (liftedPart tuples (·.z))) 0)
  (List.range (halvings count - sliceBits)).foldlM
      (halvingStep K ctx buildingBlocks (sliceWidth count))
    (conv K ctx p.1, conv K ctx p.2.1, p.2.2)

private theorem checkViews_eq_head (tuples : List (Tuple C)) (h : (tuples.map (·.count)).sum ≠ 0) :
    checkViews hash K ctx buildingBlocks tuples =
      checkHead hash K ctx buildingBlocks tuples >>=
        tailStep K ctx buildingBlocks (tuples.map (·.count)).sum := by
  rw [checkViews_eq hash K ctx buildingBlocks tuples h]
  simp only [checkHead, bind_assoc]

end Head

section Timing

variable (hash : Hash C (OracleComp (unifSpec + hs))) [Field E] [Algebra Bit E] (K : Constants C E)
  (ctx : Context C)

private theorem timedS_checkHead (tuples : List (Tuple C)) {N : ℕ}
    (count : (tuples.map (·.count)).sum = N) :
    TimedS (2 * halvings N + 1) (checkHead hash K ctx (realCheckBuildingBlocks hash K ctx) tuples) := by
  have hs : sliceBits ≤ halvings N := Nat.le_add_right _ _
  unfold checkHead
  simp only [count]
  rw [show 2 * halvings N + 1 = 1 + (0 + ((List.range sliceBits).length * 2 +
      (List.range (halvings N - sliceBits)).length * 2)) by simp only [List.length_range]; omega]
  apply (timedS_coin hash K ctx _).seq
  intro τ
  apply (timedS_lift (timed_require _)).seq
  intro _
  apply (timedS_foldlM _ 2 (fun acc j => ?_) _ _).seq
  · intro p
    refine timedS_foldlM _ 2 (fun acc j => ?_) _ _
    obtain ⟨A, B, D⟩ := acc
    dsimp only [halvingStep]
    exact (timedS_extendMult hash K ctx _).seq fun _ =>
      (timedS_coin hash K ctx _).seq fun _ => timedS_pure _
  · obtain ⟨xs, ys, D⟩ := acc
    dsimp only [sliceStep]
    exact (timedS_sliceReshare hash K ctx _ j _).seq fun _ =>
      (timedS_coin hash K ctx _).seq fun _ => timedS_pure _

/-- A single check runs `checkViews` on the pending tuples and updates the run state. -/
theorem exec_check (mode : ReshareMode) (em : Option (Emulation C)) (s : ExecState C P) :
    (Program.exec hash K mode em ([.check] : Program P)).runFrom s =
      (fun p => { s with run := p.2 }) <$>
        (checkViews hash K s.ctx (realCheckBuildingBlocks hash K s.ctx) s.tuples).run s.run := by
  simp [Program.exec, Instr.exec, ExecM.runFrom, party]

end Timing

/-- If each live operator has the same positive tuple bit count, the check has the law of the head
followed by the tail with the remaining rounds. -/
theorem phase_check_split [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E]
    [Algebra Bit E] (real : Hash C (OracleComp (unifSpec + hs))) (K : Constants C E)
    (mode : ReshareMode) (em : Option (Emulation C)) (D : Coalition C)
    (net : NetAdversary (StreamWorld hs C) C E) {N : ℕ} (hN : N ≠ 0) (b : ℕ)
    (c : Cut C P (World hs C) net.State)
    (counts : ∀ i s, c.1.2 i = some s → (s.tuples.map (·.count)).sum = N) :
    phase worldRoles D net (2 * halvings N + 1 + b)
        (Program.exec (hiddenHash real D) K mode em ([.check] : Program P)) c =ᵈ
      (executePhase worldRoles D net (2 * halvings N + 1) c.1.1
          (fun i => (c.1.2 i).elim failure fun s => (fun x => (s, x)) <$>
            (checkHead (hiddenHash real D) K s.ctx (realCheckBuildingBlocks (hiddenHash real D) K s.ctx)
              s.tuples).run s.run) >>= fun r =>
        executePhase worldRoles D net b r.1 fun i => (r.2 i).elim failure fun x =>
          (fun y => { x.1 with run := y.2 }) <$>
            (tailStep K x.1.ctx (realCheckBuildingBlocks (hiddenHash real D) K x.1.ctx) N
              x.2.1).run x.2.2).run c.2 := by
  rw [phase_eq_elim]
  have form : (fun i => (c.1.2 i).elim failure
      (Program.exec (hiddenHash real D) K mode em ([.check] : Program P)).runFrom) =
      fun i => ((c.1.2 i).elim failure fun s => (fun x => (s, x)) <$>
        (checkHead (hiddenHash real D) K s.ctx (realCheckBuildingBlocks (hiddenHash real D) K s.ctx)
          s.tuples).run s.run) >>= fun x =>
        (fun y => { x.1 with run := y.2 }) <$>
          (tailStep K x.1.ctx (realCheckBuildingBlocks (hiddenHash real D) K x.1.ctx) N
            x.2.1).run x.2.2 := by
    funext i
    cases hc : c.1.2 i with
    | none => simp only [Option.elim, failure_bind]
    | some s =>
      simp only [Option.elim]
      rw [exec_check, checkViews_eq_head _ _ _ _ _ (by rw [counts i s hc]; exact hN),
        counts i s hc]
      simp only [StateT.run_bind, map_bind, bind_map_left]
  rw [form]
  refine phaseSplit D net _ b c.1.1 _ _ c.2 fun i _ => ?_
  cases hc : c.1.2 i with
  | none => exact timed_failure _
  | some s => exact timed_map _ (timedS_checkHead _ K s.ctx s.tuples (counts i s hc) s.run)

end ThresholdLeanXmss.Mpc
