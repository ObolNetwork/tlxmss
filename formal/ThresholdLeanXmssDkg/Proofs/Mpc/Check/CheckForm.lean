module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.Shares
public import ThresholdLeanXmssDkg.Proofs.Mpc.Instr

/-!
# Local steps of the check

On a nonempty batch, the first coin precedes the slice steps, halving steps and tail. The first
slice reshare carries the view comparison.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} [Field E] [Algebra Bit E]
  (hash : Hash C (OracleComp (unifSpec + hs))) (K : Constants C E) (ctx : Context C)
  (buildingBlocks : CheckBuildingBlocks hs C E RealSpec)

/-- The values of a part of the tuples, as one vector over `E` for each term. -/
def liftedPart (tuples : List (Tuple C)) (part : Tuple C → Shares C Bit) : Shares C E :=
  fun T k =>
    (tuples.flatMap fun τ => vector τ.count fun g => algebraMap Bit E (part τ T g)).getD k 0

/-- One slice step of the check. The reshare of the first step has the comparison of the views in its
frame. -/
def sliceStep (τ : List E) (count : ℕ) :
    Shares C E × Shares C E × E → ℕ → RunM hs C E RealSpec (Shares C E × Shares C E × E) :=
  fun (xs, ys, D) j => do
    let half := sliceWidth count * 2 ^ (sliceBits - 1 - j)
    let rest := fun k => coinProduct τ 0 (sliceBits - 1 - j) (k / sliceWidth count)
    let products := [.replicated (fun T k => rest k * xs T k) ys half,
      .replicated (fun T k => rest k * (xs T k + xs T (k + half))) (fun T k => ys T k + ys T
          (k + half)) half]
    let t ← (if j = 0 then
        compareMult hash K ctx
          (fun b : Fin (Nat.clog 2 (viewBitsOf count)) => τ.getD (coins count + b) 0) products
      else buildingBlocks.extendMult products)
    let r := (← buildingBlocks.coin 1).getD 0 0
    let t₀ := conv K ctx t 0
    let tInf := conv K ctx t 1
    let t₁ := (D + t₀) / τ.getD (sliceBits - 1 - j) 0
    let fold := fun (v : Shares C E) T k => v T k + r * (v T k + v T (k + half))
    pure (fold xs, fold ys, (1 + r) * t₀ + r * t₁ + r * (1 + r) * tInf)

/-- One halving step of the check. -/
def halvingStep (width : ℕ) :
    (ℕ → E) × (ℕ → E) × E → ℕ → RunM hs C E RealSpec ((ℕ → E) × (ℕ → E) × E) :=
  fun (A, B, D) j => do
    let length := halvedLength^[j] width
    let half := halvedLength length
    let hi := fun (v : ℕ → E) k => if k + half < length then v (k + half) else 0
    let sum := fun (v : ℕ → E) k => v k + hi v k
    let p ← buildingBlocks.extendMult [.shamir A B half, .shamir (sum A) (sum B) half]
    let r := (← buildingBlocks.coin 1).getD 0 0
    let fold := fun (v : ℕ → E) k => v k + r * (v k + hi v k)
    pure (fold A, fold B, conv K ctx p 0 + (D + conv K ctx p 1) * r + conv K ctx p 1 * r ^ 2)

/-- **Check tail.** Draw the masks, reshare, test the final challenge and open the shares. -/
def tailStep (_count : ℕ) : (ℕ → E) × (ℕ → E) × E → RunM hs C E RealSpec Unit :=
  fun (A, B, D) => do
    let w ← buildingBlocks.randElements 2
    let wa := conv K ctx w.1 0
    let wb := conv K ctx w.1 1
    let q ← buildingBlocks.extendMult [.shamir (fun _ => wa) (fun _ => wb) 1,
      .shamir (fun _ => wa + A 0) (fun _ => wb + B 0) 1]
    let q₀ := conv K ctx q 0
    let q₂ := conv K ctx q 1
    let r := (← buildingBlocks.coin 1).getD 0 0
    StateT.lift (require (r ≠ 0 ∧ r ≠ 1))
    let opened ← StateT.lift (openSh K ctx (fun k => match k with
      | 0 => wa + r * (wa + A 0)
      | 1 => wb + r * (wb + B 0)
      | _ => q₀ + (D + q₀ + q₂) * r + q₂ * r ^ 2) 3)
    StateT.lift (require (opened 0 * opened 1 = opened 2))

/-- **Front of the tail.** Draw the masks, reshare and draw the last coin. -/
def tailFront (_count : ℕ) (A B : ℕ → E) : RunM hs C E RealSpec ((E × E × E × E) × List E) := do
  let w ← buildingBlocks.randElements 2
  let wa := conv K ctx w.1 0
  let wb := conv K ctx w.1 1
  let q ← buildingBlocks.extendMult [.shamir (fun _ => wa) (fun _ => wb) 1,
    .shamir (fun _ => wa + A 0) (fun _ => wb + B 0) 1]
  let last ← buildingBlocks.coin 1
  pure ((wa, wb, conv K ctx q 0, conv K ctx q 1), last)

/-- **Back of the tail.** Reject zero and one as challenges, then run the final `OpenSh`. -/
def tailBack (_count : ℕ) (A B : ℕ → E) (D : E) (m : E × E × E × E) (last : List E) :
    RunM hs C E RealSpec Unit := do
  let r := last.getD 0 0
  StateT.lift (require (r ≠ 0 ∧ r ≠ 1))
  let opened ← StateT.lift (openSh K ctx (fun k => match k with
    | 0 => m.1 + r * (m.1 + A 0)
    | 1 => m.2.1 + r * (m.2.1 + B 0)
    | _ => m.2.2.1 + (D + m.2.2.1 + m.2.2.2) * r + m.2.2.2 * r ^ 2) 3)
  StateT.lift (require (opened 0 * opened 1 = opened 2))

/-- The front of the tail supplies the masks and challenge for the back. -/
theorem tailStep_eq (count : ℕ) (A B : ℕ → E) (D : E) :
    tailStep K ctx buildingBlocks count (A, B, D) =
      tailFront K ctx buildingBlocks count A B >>= fun x =>
        tailBack K ctx count A B D x.1 x.2 := by
  simp only [tailStep, tailFront, tailBack, bind_assoc, pure_bind]

/-- The normal form of the check of a nonempty batch. -/
theorem checkViews_eq (tuples : List (Tuple C)) (h : (tuples.map (·.count)).sum ≠ 0) :
    checkViews hash K ctx buildingBlocks tuples = (do
      let count := (tuples.map (·.count)).sum
      let τ ← buildingBlocks.coin (coins count + Nat.clog 2 (viewBitsOf count))
      StateT.lift (require (∀ b < sliceBits, τ.getD b 0 ≠ 0))
      let p ← (List.range sliceBits).foldlM (sliceStep hash K ctx buildingBlocks τ count)
        ((fun T k => wordWeightOf K τ count k * liftedPart tuples (·.x) T k : Shares C E),
          liftedPart tuples (·.y), conv K ctx (claimOf K τ count (liftedPart tuples (·.z))) 0)
      let p' ← (List.range (halvings count - sliceBits)).foldlM
          (halvingStep K ctx buildingBlocks (sliceWidth count))
        (conv K ctx p.1, conv K ctx p.2.1, p.2.2)
      tailStep K ctx buildingBlocks count p') := by
  simp only [checkViews, h, ↓reduceIte]
  rfl

end ThresholdLeanXmss.Mpc
