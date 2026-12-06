module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.CheckHead
public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.CheckRounds

/-!
# Rounds in the head of the check

Each slice and halving step reshares its products before it opens the challenge. The first slice
reshare also compares the views.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} {P : Type}

section OneRound

variable {ρ α β : Type}

/-- The image of a program of one round is a program of one round. -/
theorem map_oneRound (l : OracleComp (unifSpec + hs) ρ) (out : ρ → Mail C E)
    (post : ρ → Mail C E → OracleComp (unifSpec + hs) (Option α)) (f : α → β) :
    f <$> oneRound l out post = oneRound l out fun r inbox => Option.map f <$> post r inbox := by
  unfold oneRound
  simp only [map_bind]
  refine bind_congr fun r => bind_congr fun inbox => ?_
  apply OptionT.ext
  simp [OptionT.run_map]

/-- A program of one round and then a local result is a program of one round. -/
theorem oneRound_bind_mk (l : OracleComp (unifSpec + hs) ρ) (out : ρ → Mail C E)
    (post : ρ → Mail C E → OracleComp (unifSpec + hs) (Option α)) (g : α → Option β) :
    (oneRound l out post >>= fun x => OptionT.mk (pure (g x)) : PartyM hs C E RealSpec β) =
      oneRound l out fun r inbox => (fun o => o.bind g) <$> post r inbox := by
  unfold oneRound
  simp only [bind_assoc]
  refine bind_congr fun r => bind_congr fun inbox => ?_
  apply OptionT.ext
  simp only [OptionT.run_bind, OptionT.run_mk]
  rw [map_eq_bind_pure_comp, liftComp_bind]
  unfold Option.elimM
  refine bind_congr fun (o : Option α) => ?_
  cases o <;> simp

/-- The image of a test and then a value is a local result. -/
private theorem map_require_bind_pure (c : Prop) (x : α) (f : α → β) :
    (f <$> (require c >>= fun _ => pure x) : PartyM hs C E RealSpec β) =
      OptionT.mk (pure (if c then some (f x) else none)) := by
  by_cases h : c <;> simp [require, h] <;> rfl

end OneRound

section Steps

variable [Field E] [Algebra Bit E] (hash : Hash C (OracleComp (unifSpec + StreamWorld hs C)))
  (K : Constants C E) (N : ℕ)

/-- The first coin with its test at one entry is a program of one round. -/
theorem firstCoinAt_eq (s : ExecState C P) :
    firstCoinAt hash K N s =
      oneRound (checkDraws hash K s.ctx 1 ((coins N + Nat.clog 2 (viewBitsOf N))) s.run.label)
        (fun rz => openShOut s.ctx (conv K s.ctx rz.1) ((coins N + Nat.clog 2 (viewBitsOf N))))
        (fun rz inbox => pure (if openShOk K s.ctx (conv K s.ctx rz.1) ((coins N + Nat.clog 2 (viewBitsOf N))) inbox ∧
            ∀ b < sliceBits,
              (vector ((coins N + Nat.clog 2 (viewBitsOf N))) (openShValue K s.ctx (conv K s.ctx rz.1) inbox)).getD b 0 ≠ 0
          then some (s, vector ((coins N + Nat.clog 2 (viewBitsOf N))) (openShValue K s.ctx (conv K s.ctx rz.1) inbox),
            sliceInit K N s (vector ((coins N + Nat.clog 2 (viewBitsOf N))) (openShValue K s.ctx (conv K s.ctx rz.1) inbox)),
            ({ s.run with label := s.run.label + 1 } : RunState C))
          else none)) := by
  unfold firstCoinAt
  simp only [StateT.run_bind, coin_run, StateT.run_lift, bind_assoc, StateT.run_pure, pure_bind]
  rw [map_bind]
  simp only [map_require_bind_pure]
  rw [oneRound_bind_mk]
  congr 1
  funext rz inbox
  by_cases ok : openShOk K s.ctx (conv K s.ctx rz.1) ((coins N + Nat.clog 2 (viewBitsOf N))) inbox <;> simp [ok]

/-- The two reshared vectors of slice step `j`. -/
def sliceProducts (τ : List E) (j : ℕ) (acc : Shares C E × Shares C E × E) : List (Product C E) :=
  [.replicated (fun T k => coinProduct τ 0 (sliceBits - 1 - j) (k / sliceWidth N) * acc.1 T k) acc.2.1
      (sliceWidth N * 2 ^ (sliceBits - 1 - j)),
    .replicated (fun T k => coinProduct τ 0 (sliceBits - 1 - j) (k / sliceWidth N) *
        (acc.1 T k + acc.1 T (k + sliceWidth N * 2 ^ (sliceBits - 1 - j))))
      (fun T k => acc.2.1 T k + acc.2.1 T (k + sliceWidth N * 2 ^ (sliceBits - 1 - j)))
      (sliceWidth N * 2 ^ (sliceBits - 1 - j))]

/-- The vectors and the claim after slice step `j`, from the reshared values `t` and the
challenge `r`. -/
def sliceNext (ctx : Context C) (τ : List E) (j : ℕ) (acc : Shares C E × Shares C E × E)
    (t : Shares C E) (r : E) : Shares C E × Shares C E × E :=
  (fun T k => acc.1 T k + r * (acc.1 T k + acc.1 T (k + sliceWidth N * 2 ^ (sliceBits - 1 - j))),
    fun T k => acc.2.1 T k + r * (acc.2.1 T k + acc.2.1 T (k + sliceWidth N * 2 ^ (sliceBits - 1 - j))),
    (1 + r) * conv K ctx t 0 + r * ((acc.2.2 + conv K ctx t 0) / τ.getD (sliceBits - 1 - j) 0) +
      r * (1 + r) * conv K ctx t 1)

/-- The reshare round for the products of a slice step. -/
def sliceReshareAt (j : ℕ) (e : SliceEntry C P E) :
    PartyM (StreamWorld hs C) C E RealSpec (SliceEntry C P E × Shares C E) :=
  (fun y => ((e.1, e.2.1, e.2.2.1, y.2), y.1)) <$>
    ((realCheckBuildingBlocks hash K e.1.ctx).extendMult (sliceProducts N e.2.1 j e.2.2.1)).run
      e.2.2.2

/-- The first slice reshare carries the view comparison in its frame. -/
def sliceCompareAt (e : SliceEntry C P E) :
    PartyM (StreamWorld hs C) C E RealSpec (SliceEntry C P E × Shares C E) :=
  (fun y => ((e.1, e.2.1, e.2.2.1, y.2), y.1)) <$>
    (compareMult hash K e.1.ctx (fun b : Fin (Nat.clog 2 (viewBitsOf N)) => e.2.1.getD (coins N + b) 0)
      (sliceProducts N e.2.1 0 e.2.2.1)).run e.2.2.2

/-- The slice coin round opens the challenge and folds the vectors locally. -/
def sliceCoinAt (j : ℕ) (x : SliceEntry C P E × Shares C E) :
    PartyM (StreamWorld hs C) C E RealSpec (SliceEntry C P E) :=
  (fun y => (x.1.1, x.1.2.1, sliceNext K N x.1.1.ctx x.1.2.1 j x.1.2.2.1 x.2 (y.1.getD 0 0), y.2)) <$>
    ((realCheckBuildingBlocks hash K x.1.1.ctx).coin 1).run x.1.2.2.2

/-- A slice step reshares before it opens the coin. The first reshare also compares the views. -/
private theorem sliceStepAt_eq_ite (j : ℕ) (e : SliceEntry C P E) :
    sliceStepAt hash K N j e =
      (if j = 0 then sliceCompareAt hash K N e else sliceReshareAt hash K N j e) >>=
        sliceCoinAt hash K N j := by
  obtain ⟨s, τ, ⟨xs, ys, D⟩, st⟩ := e
  by_cases hj : j = 0
  · subst hj
    simp only [sliceStepAt, sliceCompareAt, sliceCoinAt, sliceStep, StateT.run_bind, map_bind,
      bind_map_left, bind_pure_comp, StateT.run_map, Functor.map_map, ite_true]
    rfl
  · simp only [sliceStepAt, sliceReshareAt, sliceCoinAt, sliceStep, StateT.run_bind, map_bind,
      bind_map_left, bind_pure_comp, StateT.run_map, Functor.map_map, hj, ite_false]
    rfl

/-- After the first slice step, each slice reshare precedes its coin without a view comparison. -/
private theorem sliceStepAt_eq (j : ℕ) (hj : j ≠ 0) (e : SliceEntry C P E) :
    sliceStepAt hash K N j e = sliceReshareAt hash K N j e >>= sliceCoinAt hash K N j := by
  simp only [sliceStepAt_eq_ite, hj, ↓reduceIte]

/-- The first slice step is its reshare with the comparison of the views and then its coin. -/
private theorem sliceStepAt_zero (e : SliceEntry C P E) :
    sliceStepAt hash K N 0 e = sliceCompareAt hash K N e >>= sliceCoinAt hash K N 0 := by
  simp only [sliceStepAt_eq_ite, ↓reduceIte]

/-- The two reshared inner products of halving step `j`. -/
def halvingProducts (j : ℕ) (acc : (ℕ → E) × (ℕ → E) × E) : List (Product C E) :=
  let length := halvedLength^[j] (sliceWidth N)
  let hi := fun (v : ℕ → E) k => if k + halvedLength length < length then v (k + halvedLength length)
    else 0
  [.shamir acc.1 acc.2.1 (halvedLength length),
    .shamir (fun k => acc.1 k + hi acc.1 k) (fun k => acc.2.1 k + hi acc.2.1 k) (halvedLength length)]

/-- The vectors and the claim after halving step `j`, from the reshared values `p` and the
challenge `r`. -/
def halvingNext (ctx : Context C) (j : ℕ) (acc : (ℕ → E) × (ℕ → E) × E) (p : Shares C E) (r : E) :
    (ℕ → E) × (ℕ → E) × E :=
  let length := halvedLength^[j] (sliceWidth N)
  let hi := fun (v : ℕ → E) k => if k + halvedLength length < length then v (k + halvedLength length)
    else 0
  (fun k => acc.1 k + r * (acc.1 k + hi acc.1 k), fun k => acc.2.1 k + r * (acc.2.1 k + hi acc.2.1 k),
    conv K ctx p 0 + (acc.2.2 + conv K ctx p 1) * r + conv K ctx p 1 * r ^ 2)

/-- The reshare round for the products of a halving step. -/
def halvingReshareAt (j : ℕ) (e : HeadEntry C P E) :
    PartyM (StreamWorld hs C) C E RealSpec (HeadEntry C P E × Shares C E) :=
  (fun y => ((e.1, e.2.1, y.2), y.1)) <$>
    ((realCheckBuildingBlocks hash K e.1.ctx).extendMult (halvingProducts N j e.2.1)).run e.2.2

/-- The halving coin round opens the challenge and folds the vectors locally. -/
def halvingCoinAt (j : ℕ) (x : HeadEntry C P E × Shares C E) :
    PartyM (StreamWorld hs C) C E RealSpec (HeadEntry C P E) :=
  (fun y => (x.1.1, halvingNext K N x.1.1.ctx j x.1.2.1 x.2 (y.1.getD 0 0), y.2)) <$>
    ((realCheckBuildingBlocks hash K x.1.1.ctx).coin 1).run x.1.2.2

/-- Halving step `j` is its reshare and then its coin. -/
private theorem halvingStepAt_eq (j : ℕ) (e : HeadEntry C P E) :
    halvingStepAt hash K N j e = halvingReshareAt hash K N j e >>= halvingCoinAt hash K N j := by
  obtain ⟨s, ⟨A, B, D⟩, st⟩ := e
  simp only [halvingStepAt, halvingReshareAt, halvingCoinAt, halvingStep, StateT.run_bind, map_bind,
    bind_map_left, bind_pure_comp, StateT.run_map, Functor.map_map]
  rfl

end Steps

section Phases

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E]
  (hash : Hash C (OracleComp (unifSpec + StreamWorld hs C))) (K : Constants C E) (N : ℕ)
  (D : Coalition C) (net : NetAdversary (StreamWorld hs C) C E)

/-- The phase of slice step `j` is the phase of its reshare and then the phase of its coin. -/
theorem cutPhase_sliceStepAt (j : ℕ) (hj : j ≠ 0)
    (c : (net.State × (C.Party → Option (SliceEntry C P E))) × World hs C) :
    cutPhase D net 2 (sliceStepAt hash K N j) c =ᵈ
      (cutPhase D net 1 (sliceReshareAt hash K N j) c >>=
        cutPhase D net 1 (sliceCoinAt hash K N j)) := by
  rw [show sliceStepAt hash K N j = fun e => sliceReshareAt hash K N j e >>= sliceCoinAt hash K N j
    from funext (sliceStepAt_eq hash K N j hj)]
  exact cutPhase_bind D net 1 1 _ _ (fun e => timed_map _ (timedS_extendMult hash K _ _ _)) c

/-- The first slice step has the law of the reshare with view comparison followed by the coin. -/
theorem cutPhase_sliceStepAt_zero
    (c : (net.State × (C.Party → Option (SliceEntry C P E))) × World hs C) :
    cutPhase D net 2 (sliceStepAt hash K N 0) c =ᵈ
      (cutPhase D net 1 (sliceCompareAt hash K N) c >>=
        cutPhase D net 1 (sliceCoinAt hash K N 0)) := by
  rw [show sliceStepAt hash K N 0 = fun e => sliceCompareAt hash K N e >>= sliceCoinAt hash K N 0
    from funext (sliceStepAt_zero hash K N)]
  exact cutPhase_bind D net 1 1 _ _ (fun e => timed_map _ (timedS_compareMult hash K _ _ _ _)) c

/-- The phase of halving step `j` is the phase of its reshare and then the phase of its coin. -/
theorem cutPhase_halvingStepAt (j : ℕ)
    (c : (net.State × (C.Party → Option (HeadEntry C P E))) × World hs C) :
    cutPhase D net 2 (halvingStepAt hash K N j) c =ᵈ
      (cutPhase D net 1 (halvingReshareAt hash K N j) c >>=
        cutPhase D net 1 (halvingCoinAt hash K N j)) := by
  rw [show halvingStepAt hash K N j = fun e => halvingReshareAt hash K N j e >>=
    halvingCoinAt hash K N j from funext (halvingStepAt_eq hash K N j)]
  exact cutPhase_bind D net 1 1 _ _ (fun e => timed_map _ (timedS_extendMult hash K _ _ _)) c

end Phases

end ThresholdLeanXmss.Mpc
