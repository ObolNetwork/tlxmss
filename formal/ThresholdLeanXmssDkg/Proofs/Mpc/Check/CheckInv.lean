module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.CheckSound
public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.Interpolation
public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.CheckStepForms
public import ThresholdLeanXmssDkg.Proofs.Mpc.RerandRel

/-!
# Invariants of the check

Each cut relates the two runs to their states before the check and records the coins, vectors and
claim. The view comparison uses the split condition of BGIN20.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ThresholdLeanXmss.Mpc (Transports)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {ι : Type} [indexDecEq : DecidableEq ι] {hs : OracleSpec ι} [sampleRange : ∀ t, SampleableType (hs.Range t)]
  {C : Committee} {E : Type} {P : Type}

section Inv

variable (real : Hash C (OracleComp (unifSpec + hs))) [Field E] [Algebra Bit E]
  (K : Constants C E) (R : Run C P) (pre : Program P) (s : Sym) {σ : Type}

/-- **Honest value.** Interpolate the shares of the first `C.t` honest operators at zero, taking a
missing share as zero. -/
def honestValue (share : C.Party → Option E) : E :=
  interpolate K R.D.1 (fun i => (share i).getD 0) 0

/-- **Slice target.** The inner product uses weights from the first `sliceBits - j` coins at slice
step `j`. -/
def sliceTarget (N j : ℕ) (τ : List E) (x y : ℕ → E) : E :=
  ∑ k ∈ Finset.range (sliceWidth N * 2 ^ (sliceBits - j)),
    coinProduct τ 0 (sliceBits - j) (k / sliceWidth N) * x k * y k

/-- **Check frame.** Each cut preserves the states before the check and tracks the run states,
next round label and maximum view length. -/
structure CheckFrame {ρ : Type} (st : ρ → ExecState C P) (run : ρ → RunState C) (label bound : ℕ)
    (cL₀ cR₀ : Cut C P (World hs C) σ) (xL xR : (σ × (C.Party → Option ρ)) × World hs C) :
    Prop where
  /-- The cuts before the check are related. The back reads it for each field of `Related`. -/
  before : Related real R pre s cL₀ cR₀
  /-- The caches only grow. The back reads it for `clear` and `correct`. -/
  growsL : cL₀.2 ≤ xL.2
  growsR : cR₀.2 ≤ xR.2
  /-- A live entry has the state of its operator before the check. Each step and the back read
  it for the schedule and the copies. -/
  stateL : ∀ i e, xL.1.2 i = some e → cL₀.1.2 i = some (st e)
  stateR : ∀ i e, xR.1.2 i = some e → cR₀.1.2 i = some (st e)
  /-- The states of the adversary are equal. Each network round reads it. -/
  adversary : xL.1.1 = xR.1.1
  /-- The same honest operators are live. Each network round reads it. -/
  live : ∀ i, (xL.1.2 i).isSome = (xR.1.2 i).isSome
  /-- The caches of the hash oracles are equal. Each network round reads it. -/
  hash : xL.2.1 = xR.2.1
  /-- Stream inputs from the next label onward are fresh for subsequent draws. -/
  freshL : FreshFrom R label xL.2
  freshR : FreshFrom R label xR.2
  /-- The run state has the next label and the tag, and its views extend the views before the
  check. The back reads it for the schedule and the views. -/
  runL : ∀ i e, xL.1.2 i = some e → (run e).label = label ∧ (run e).tag = (st e).run.tag ∧
    ∀ T, (st e).run.history T <+: (run e).history T
  runR : ∀ i e, xR.1.2 i = some e → (run e).label = label ∧ (run e).tag = (st e).run.tag ∧
    ∀ T, (st e).run.history T <+: (run e).history T
  /-- The views of a term that the coalition holds are equal in the two runs. The comparison and
  the back read it for `known`. -/
  knownViews : ∀ i a b, xL.1.2 i = some a → xR.1.2 i = some b → ∀ T, KnownTo R.D.1 T →
    (run a).history T = (run b).history T
  /-- A term that the coalition lacks has one view in each run. The comparison and the back read
  it for `lackedL` and `lackedR`. -/
  lackedViewsL : ∀ i j a b, xL.1.2 i = some a → xL.1.2 j = some b → ∀ T, ¬ KnownTo R.D.1 T →
    i ∈ C.holders T → j ∈ C.holders T → (run a).history T = (run b).history T
  lackedViewsR : ∀ i j a b, xR.1.2 i = some a → xR.1.2 j = some b → ∀ T, ¬ KnownTo R.D.1 T →
    i ∈ C.holders T → j ∈ C.holders T → (run a).history T = (run b).history T
  /-- The views of the holders of a term have one length, at most `bound`. The next reshare and
  the back read it for `views`. -/
  views : ∃ len : C.Term → ℕ, (∀ T, len T ≤ bound) ∧
    (∀ i a, xL.1.2 i = some a → ∀ T, i ∈ C.holders T → ((run a).history T).length = len T) ∧
    ∀ i a, xR.1.2 i = some a → ∀ T, i ∈ C.holders T → ((run a).history T).length = len T

/-- **Slice soundness.** When all honest operators are live, a nonzero additive error before the
check makes the claim differ from its target under the first coin. -/
def SliceSound (N j : ℕ) (c₀ : Cut C P (World hs C) σ)
    (x : (σ × (C.Party → Option (SliceEntry C P E))) × World hs C) : Prop :=
  (∀ i, i ∉ R.D.1 → (x.1.2 i).isSome) →
    AllLive R.D c₀.1.2 → NoSplit c₀.1.2 → (∃ k g, deviation R.D c₀.1.2 k g ≠ 0) →
    ∀ τ : List E, (∀ i e, x.1.2 i = some e → e.2.1 = τ) →
    honestValue K R (fun i => (x.1.2 i).map (·.2.2.1.2.2)) ≠
      sliceTarget N j τ
        (fun k => honestValue K R fun i => (x.1.2 i).map fun e => conv K e.1.ctx e.2.2.1.1 k)
        (fun k => honestValue K R fun i => (x.1.2 i).map fun e => conv K e.1.ctx e.2.2.1.2.1 k)

/-- The first coin of each entry has nonzero slice coins, and when each honest operator is live,
all entries have one first coin. -/
def SliceCoins (N : ℕ) (x : (σ × (C.Party → Option (SliceEntry C P E))) × World hs C) : Prop :=
  (∀ i e, x.1.2 i = some e → e.2.1.length = (coins N + Nat.clog 2 (viewBitsOf N)) ∧ ∀ b < sliceBits, e.2.1.getD b 0 ≠ 0) ∧
    ((∀ i, i ∉ R.D.1 → (x.1.2 i).isSome) → ∃ τ : List E, ∀ i e, x.1.2 i = some e → e.2.1 = τ)

/-- When each honest operator is live, the vectors of a term that the coalition lacks are equal at
its holders. -/
def SliceAgree (x : (σ × (C.Party → Option (SliceEntry C P E))) × World hs C) : Prop :=
  (∀ i, i ∉ R.D.1 → (x.1.2 i).isSome) → ∀ i j a b, x.1.2 i = some a → x.1.2 j = some b →
    ∀ T, ¬ KnownTo R.D.1 T → i ∈ C.holders T → j ∈ C.holders T →
      a.2.2.1.1 T = b.2.2.1.1 T ∧ a.2.2.1.2.1 T = b.2.2.1.2.1 T

/-- **Claim shares.** Each claim is a converted share at the first position. Shares agree across
runs on known terms. If every honest operator is live, holders agree on each term that the
coalition lacks. -/
def ClaimPre {ρ : Type} (ctx : ρ → Context C) (claim : ρ → E) (stL stR : C.Party → Option ρ) :
    Prop :=
  ∃ W W' : C.Party → Shares C E,
    ((∀ i, i ∉ R.D.1 → (stL i).isSome) → ∀ i j T, ¬ KnownTo R.D.1 T → i ∈ C.holders T →
      j ∈ C.holders T → W i T = W j T ∧ W' i T = W' j T) ∧
    ∀ i a b, stL i = some a → stR i = some b →
      claim a = conv K (ctx a) (W i) 0 ∧ claim b = conv K (ctx b) (W' i) 0 ∧
        ∀ T, KnownTo R.D.1 T → W i T = W' i T

/-- **Slice claim error.** If all honest operators are live and the initial cut has no split,
honest holders agree across runs on known terms. Both runs have the same difference between the
claim and its target. -/
def SliceErrEq (N j : ℕ) (cL₀ : Cut C P (World hs C) σ)
    (xL xR : (σ × (C.Party → Option (SliceEntry C P E))) × World hs C) : Prop :=
  (∀ i, i ∉ R.D.1 → (xL.1.2 i).isSome) → NoSplit cL₀.1.2 →
    (∀ i i' a b, xL.1.2 i = some a → xL.1.2 i' = some b → ∀ T, KnownTo R.D.1 T →
      i ∈ C.holders T → i' ∈ C.holders T →
        a.2.2.1.1 T = b.2.2.1.1 T ∧ a.2.2.1.2.1 T = b.2.2.1.2.1 T) ∧
    ∀ τ : List E, (∀ i e, xL.1.2 i = some e → e.2.1 = τ) →
      honestValue K R (fun i => (xL.1.2 i).map (·.2.2.1.2.2)) -
          sliceTarget N j τ
            (fun k => honestValue K R fun i => (xL.1.2 i).map fun e => conv K e.1.ctx e.2.2.1.1 k)
            (fun k => honestValue K R fun i => (xL.1.2 i).map fun e => conv K e.1.ctx e.2.2.1.2.1 k) =
        honestValue K R (fun i => (xR.1.2 i).map (·.2.2.1.2.2)) -
          sliceTarget N j τ
            (fun k => honestValue K R fun i => (xR.1.2 i).map fun e => conv K e.1.ctx e.2.2.1.1 k)
            (fun k => honestValue K R fun i => (xR.1.2 i).map fun e => conv K e.1.ctx e.2.2.1.2.1 k)

/-- **Halving claim error.** If all honest operators are live and the initial cut has no split,
the vectors come from shares that agree among honest holders and match across runs on known terms.
Both runs have the same difference between the claim and the inner product. -/
def HalvingErrEq (N j : ℕ) (cL₀ : Cut C P (World hs C) σ)
    (xL xR : HeadCut C P E (World hs C) σ) : Prop :=
  (∀ i, i ∉ R.D.1 → (xL.1.2 i).isSome) → NoSplit cL₀.1.2 →
    (∃ U V U' V' : C.Party → Shares C E,
      (∀ i i' T, i ∉ R.D.1 → i' ∉ R.D.1 → i ∈ C.holders T → i' ∈ C.holders T →
        U i T = U i' T ∧ V i T = V i' T ∧ U' i T = U' i' T ∧ V' i T = V' i' T) ∧
      ∀ i a b, xL.1.2 i = some a → xR.1.2 i = some b →
        a.2.1.1 = conv K a.1.ctx (U i) ∧ a.2.1.2.1 = conv K a.1.ctx (V i) ∧
          b.2.1.1 = conv K b.1.ctx (U' i) ∧ b.2.1.2.1 = conv K b.1.ctx (V' i) ∧
            ∀ T, KnownTo R.D.1 T → U i T = U' i T ∧ V i T = V' i T) ∧
    honestValue K R (fun i => (xL.1.2 i).map (·.2.1.2.2)) -
        ∑ k ∈ Finset.range (halvedLength^[j] (sliceWidth N)),
          honestValue K R (fun i => (xL.1.2 i).map (·.2.1.1 k)) *
            honestValue K R (fun i => (xL.1.2 i).map (·.2.1.2.1 k)) =
      honestValue K R (fun i => (xR.1.2 i).map (·.2.1.2.2)) -
        ∑ k ∈ Finset.range (halvedLength^[j] (sliceWidth N)),
          honestValue K R (fun i => (xR.1.2 i).map (·.2.1.1 k)) *
            honestValue K R (fun i => (xR.1.2 i).map (·.2.1.2.1 k))

/-- **Reshare error.** If all honest operators are live and the initial cut has no split, each
reshared output differs from its product by the same amount in both runs. -/
def ReshareErrEq {ρ : Type} (ctx : ρ → Context C) (out : ρ → Shares C E) (prodL prodR : ℕ → E)
    (cL₀ : Cut C P (World hs C) σ) (stL stR : C.Party → Option ρ) : Prop :=
  (∀ i, i ∉ R.D.1 → (stL i).isSome) → NoSplit cL₀.1.2 → ∀ k < 2,
    honestValue K R (fun i => (stL i).map fun a => conv K (ctx a) (out a) k) - prodL k =
      honestValue K R (fun i => (stR i).map fun a => conv K (ctx a) (out a) k) - prodR k

/-- The weighted slice products use the low halves and the sums of the halves, respectively. -/
def sliceProd (N j : ℕ) (τ : List E) (X Y : ℕ → E) : ℕ → E := fun m =>
  let h := sliceWidth N * 2 ^ (sliceBits - 1 - j)
  let cp := fun k => coinProduct τ 0 (sliceBits - 1 - j) (k / sliceWidth N)
  if m = 0 then ∑ k ∈ Finset.range h, cp k * X k * Y k
  else ∑ k ∈ Finset.range h, cp k * (X k + X (k + h)) * (Y k + Y (k + h))

/-- The halving products use the low halves and the sums of the halves, respectively. -/
def halvingProd (N j : ℕ) (a b : ℕ → E) : ℕ → E := fun m =>
  let len := halvedLength^[j] (sliceWidth N)
  let hi := fun (v : ℕ → E) k => if k + halvedLength len < len then v (k + halvedLength len) else 0
  if m = 0 then ∑ k ∈ Finset.range (halvedLength len), a k * b k
  else ∑ k ∈ Finset.range (halvedLength len), (a k + hi a k) * (b k + hi b k)

/-- **Slice invariant.** The frame records the first coin, agreement on the vectors, the claim
error and soundness in the emulated run after each slice step. -/
def SliceInv (N j : ℕ) (xL xR : (σ × (C.Party → Option (SliceEntry C P E))) × World hs C) :
    Prop :=
  ∃ cL₀ cR₀ : Cut C P (World hs C) σ,
    CheckFrame real R pre s (·.1) (·.2.2.2) (R.label pre + 1 + 2 * j)
      (s.tupleCounts.sum + elementBits * (2 * j)) cL₀ cR₀ xL xR ∧
    /- The first coin of an operator is equal in the two runs, with nonzero slice coins, and one
    coin for all when each honest operator is live. Each slice step reads it. -/
    (∀ i a b, xL.1.2 i = some a → xR.1.2 i = some b → a.2.1 = b.2.1) ∧
    SliceCoins R N xL ∧ SliceCoins R N xR ∧
    /- The vectors of a lacked term are equal at its holders. `Conv` reads it. -/
    SliceAgree R xL ∧ SliceAgree R xR ∧
    /- The vectors of a term that the coalition holds are equal. The next reshare and `Conv`
    read it. -/
    (∀ i a b, xL.1.2 i = some a → xR.1.2 i = some b → ∀ T, KnownTo R.D.1 T →
      a.2.2.1.1 T = b.2.2.1.1 T ∧ a.2.2.1.2.1 T = b.2.2.1.2.1 T) ∧
    /- The claim is `Conv` of a sharing. The front reads it. -/
    ClaimPre K R (·.1.ctx) (·.2.2.1.2.2) xL.1.2 xR.1.2 ∧
    /- The soundness in the emulated run. The next slice step and `Conv` read it. -/
    SliceSound K R N j cR₀ xR ∧
    /- The claim error is one value in the two runs. The front reads it. -/
    SliceErrEq K R N j cL₀ xL xR

/-- **Halving soundness.** When all honest operators are live, a nonzero additive error before the
check makes the claim differ from the inner product of the honest values. -/
def HalvingSound (N j : ℕ) (c₀ : Cut C P (World hs C) σ) (x : HeadCut C P E (World hs C) σ) :
    Prop :=
  (∀ i, i ∉ R.D.1 → (x.1.2 i).isSome) →
    AllLive R.D c₀.1.2 → NoSplit c₀.1.2 → (∃ k g, deviation R.D c₀.1.2 k g ≠ 0) →
    honestValue K R (fun i => (x.1.2 i).map (·.2.1.2.2)) ≠
      ∑ k ∈ Finset.range (halvedLength^[j] (sliceWidth N)),
        honestValue K R (fun i => (x.1.2 i).map (·.2.1.1 k)) *
          honestValue K R (fun i => (x.1.2 i).map (·.2.1.2.1 k))

/-- **Halving invariant.** After conversion, each halving step tracks the converted vectors, the
claim error and soundness in the emulated run. -/
def HalvingInv (N j : ℕ) (xL xR : HeadCut C P E (World hs C) σ) : Prop :=
  ∃ cL₀ cR₀ : Cut C P (World hs C) σ,
    CheckFrame real R pre s (·.1) (·.2.2) (R.label pre + 1 + 2 * (sliceBits + j))
      (s.tupleCounts.sum + elementBits * (2 * (sliceBits + j))) cL₀ cR₀ xL xR ∧
    /- The vectors are `Conv` of vectors of terms of each operator, equal at the terms that the
    coalition holds, and equal at two holders of a lacked term when each honest operator is live.
    The next reshare and the front read it. -/
    (∃ U V U' V' : C.Party → Shares C E,
      ((∀ i, i ∉ R.D.1 → (xL.1.2 i).isSome) → ∀ i j T, ¬ KnownTo R.D.1 T → i ∈ C.holders T →
        j ∈ C.holders T → U i T = U j T ∧ V i T = V j T ∧ U' i T = U' j T ∧ V' i T = V' j T) ∧
      ∀ i a b, xL.1.2 i = some a → xR.1.2 i = some b →
        a.2.1.1 = conv K a.1.ctx (U i) ∧ a.2.1.2.1 = conv K a.1.ctx (V i) ∧
          b.2.1.1 = conv K b.1.ctx (U' i) ∧ b.2.1.2.1 = conv K b.1.ctx (V' i) ∧
            ∀ T, KnownTo R.D.1 T → U i T = U' i T ∧ V i T = V' i T) ∧
    /- The claim is `Conv` of a sharing. The front reads it. -/
    ClaimPre K R (·.1.ctx) (·.2.1.2.2) xL.1.2 xR.1.2 ∧
    /- The soundness in the emulated run. The next halving step and the front read it. -/
    HalvingSound K R N j cR₀ xR ∧
    /- The claim error is one value in the two runs. The front reads it. -/
    HalvingErrEq K R N j cL₀ xL xR

/-- The three values of the last `OpenSh` at one entry after the front. -/
def tailOpened (z : (ExecState C P × ((ℕ → E) × (ℕ → E) × E) × RunState C) ×
    ((E × E × E × E) × List E) × RunState C) : ℕ → E := fun k =>
  match k with
  | 0 => z.2.1.1.1 + z.2.1.2.getD 0 0 * (z.2.1.1.1 + z.1.2.1.1 0)
  | 1 => z.2.1.1.2.1 + z.2.1.2.getD 0 0 * (z.2.1.1.2.1 + z.1.2.1.2.1 0)
  | _ => z.2.1.1.2.2.1 + (z.1.2.1.2.2 + z.2.1.1.2.2.1 + z.2.1.1.2.2.2) * z.2.1.2.getD 0 0 +
      z.2.1.1.2.2.2 * z.2.1.2.getD 0 0 ^ 2

/-- **View comparison weights.** These follow the slice and claim coins in the first draw. -/
def viewWeights (N : ℕ) (τ : List E) : Fin (Nat.clog 2 (viewBitsOf N)) → E :=
  fun b => τ.getD (coins N + b) 0

/-- **View soundness.** If all honest operators are live with a common first coin, a split between
honest holders gives distinct weighted values for some honest holders. This is the view test of
Goyal and Song. -/
def ViewSound (N : ℕ) (x : (σ × (C.Party → Option (SliceEntry C P E))) × World hs C) : Prop :=
  (∀ i, i ∉ R.D.1 → (x.1.2 i).isSome) → ∀ τ : List E, (∀ i e, x.1.2 i = some e → e.2.1 = τ) →
  (∃ i j a b T, x.1.2 i = some a ∧ x.1.2 j = some b ∧ i ∈ C.holders T ∧ j ∈ C.holders T ∧
    a.2.2.2.history T ≠ b.2.2.2.history T) →
  ∃ i j a b T, x.1.2 i = some a ∧ x.1.2 j = some b ∧ i ∈ C.holders T ∧ j ∈ C.holders T ∧
    viewValue (viewWeights N τ) (a.2.2.2.history T) ≠ viewValue (viewWeights N τ) (b.2.2.2.history T)

/-- **Absence of a split.** If every honest operator survives the view comparison, the states
before the check have no split (BGIN20, Section 2.3.1). -/
def SplitFree {ρ : Type} (st : ρ → ExecState C P) (x : (σ × (C.Party → Option ρ)) × World hs C) :
    Prop :=
  (∀ i, i ∉ R.D.1 → (x.1.2 i).isSome) → NoSplit fun i => (x.1.2 i).map st

/-- **Final product soundness.** If all honest operators are live with the same final coin, a
nonzero additive error before the check makes the honest product test fail at any admissible
challenge. -/
def FrontSound (c₀ : Cut C P (World hs C) σ) (x : FrontCut C P E (World hs C) σ) : Prop :=
  (∀ i, i ∉ R.D.1 → (x.1.2 i).isSome) →
    AllLive R.D c₀.1.2 → NoSplit c₀.1.2 → (∃ k g, deviation R.D c₀.1.2 k g ≠ 0) →
    ∀ last : List E, (∀ i e, x.1.2 i = some e → e.2.1.2 = last) → last.getD 0 0 ≠ 0 → last.getD 0 0 ≠ 1 →
      honestValue K R (fun i => (x.1.2 i).map (tailOpened · 0)) *
          honestValue K R (fun i => (x.1.2 i).map (tailOpened · 1)) ≠
        honestValue K R (fun i => (x.1.2 i).map (tailOpened · 2))

/-- When each honest operator is live, all entries have one last coin. -/
def FrontCoins (x : FrontCut C P E (World hs C) σ) : Prop :=
  (∀ i, i ∉ R.D.1 → (x.1.2 i).isSome) → ∃ last : List E, ∀ i e, x.1.2 i = some e → e.2.1.2 = last

/-- **Front relation.** The cuts after the front agree on the openings and relate the final coin
and product test in the two runs. -/
def FrontRel (N : ℕ) (xL xR : FrontCut C P E (World hs C) σ) : Prop :=
  ∃ cL₀ cR₀ : Cut C P (World hs C) σ,
    CheckFrame real R pre s (·.1.1) (·.2.2) (R.label pre + (2 * halvings N + 4))
      (viewBitsOf s.tupleCounts.sum) cL₀ cR₀ xL xR ∧
    /- The last coin of an operator is equal in the two runs, and one coin for all when each
    honest operator is live. The test of the back reads it. -/
    (∀ i a b, xL.1.2 i = some a → xR.1.2 i = some b → a.2.1.2 = b.2.1.2) ∧
    FrontCoins R xL ∧ FrontCoins R xR ∧
    /- Each honest share of the opened values at a challenge outside `{0, 1}` is equal in the two
    runs. The last `OpenSh` reads it. -/
    (∀ i a b, xL.1.2 i = some a → xR.1.2 i = some b → a.2.1.2.getD 0 0 ≠ 0 →
      a.2.1.2.getD 0 0 ≠ 1 → tailOpened a = tailOpened b) ∧
    /- The soundness of the last product in each run. The back reads it. -/
    FrontSound K R cL₀ xL ∧ FrontSound K R cR₀ xR

end Inv

section Conv

variable (real : Hash C (OracleComp (unifSpec + hs))) [Field E] [Algebra Bit E]
  (K : Constants C E) (R : Run C P) (pre : Program P) (s : Sym)
  (net : NetAdversary (StreamWorld hs C) C E)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
/-- Each live entry after the map comes from an entry at the same operator. -/
theorem mapEntries_some {ρ ρ' : Type} (f : ρ → ρ') (x : (net.State × (C.Party → Option ρ)) × World hs C)
    {i : C.Party} {e' : ρ'} (h : (mapEntries R.D net f x).1.2 i = some e') :
    ∃ e, x.1.2 i = some e ∧ e' = f e := by
  unfold mapEntries at h
  dsimp only at h
  split_ifs at h with hi
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨e, he, rfl⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
private theorem mapEntries_eq_map {ρ ρ' : Type} (f : ρ → ρ')
    (x : (net.State × (C.Party → Option ρ)) × World hs C) (hcor : ∀ i ∈ R.D.1, x.1.2 i = none) :
    (mapEntries R.D net f x).1.2 = fun i => (x.1.2 i).map f := by
  funext i
  unfold mapEntries
  dsimp only
  split_ifs with hi
  · rw [hcor i hi, Option.map_none]
  · rfl

omit [Field E] [Algebra Bit E] in
/-- Coalition members have no local entry in the real cut of the check. -/
theorem CheckFrame.corruptL {ρ : Type} {st : ρ → ExecState C P} {run : ρ → RunState C}
    {label bound : ℕ} {cL₀ cR₀ : Cut C P (World hs C) net.State}
    {xL xR : (net.State × (C.Party → Option ρ)) × World hs C}
    (h : CheckFrame real R pre s st run label bound cL₀ cR₀ xL xR) :
    ∀ i ∈ R.D.1, xL.1.2 i = none := fun i hi => by
  cases he : xL.1.2 i with
  | none => rfl
  | some e =>
    have := h.stateL i e he
    rw [(h.before.corrupt i hi).1] at this
    exact absurd this (by simp)

omit [Field E] [Algebra Bit E] in
/-- Coalition members have no local entry in the emulated cut of the check. -/
theorem CheckFrame.corruptR {ρ : Type} {st : ρ → ExecState C P} {run : ρ → RunState C}
    {label bound : ℕ} {cL₀ cR₀ : Cut C P (World hs C) net.State}
    {xL xR : (net.State × (C.Party → Option ρ)) × World hs C}
    (h : CheckFrame real R pre s st run label bound cL₀ cR₀ xL xR) :
    ∀ i ∈ R.D.1, xR.1.2 i = none := fun i hi => by
  cases he : xR.1.2 i with
  | none => rfl
  | some e =>
    have := h.stateR i e he
    rw [(h.before.corrupt i hi).2] at this
    exact absurd this (by simp)

omit [Field E] [Algebra Bit E] in
/-- A map of the entries that keeps the state and the run state keeps the frame. -/
private theorem CheckFrame.map {ρ ρ' : Type} (f : ρ → ρ') {st : ρ → ExecState C P}
    {run : ρ → RunState C} {st' : ρ' → ExecState C P} {run' : ρ' → RunState C}
    (hst : ∀ e, st' (f e) = st e) (hrun : ∀ e, run' (f e) = run e) {label bound : ℕ}
    {cL₀ cR₀ : Cut C P (World hs C) net.State}
    {xL xR : (net.State × (C.Party → Option ρ)) × World hs C}
    (h : CheckFrame real R pre s st run label bound cL₀ cR₀ xL xR) :
    CheckFrame real R pre s st' run' label bound cL₀ cR₀ (mapEntries R.D net f xL)
      (mapEntries R.D net f xR) := by
  rw [show mapEntries R.D net f xL = ((xL.1.1, fun i => (xL.1.2 i).map f), xL.2) from
      Prod.ext (Prod.ext rfl (mapEntries_eq_map R net f xL (h.corruptL real R pre s net))) rfl,
    show mapEntries R.D net f xR = ((xR.1.1, fun i => (xR.1.2 i).map f), xR.2) from
      Prod.ext (Prod.ext rfl (mapEntries_eq_map R net f xR (h.corruptR real R pre s net))) rfl]
  obtain ⟨len, hb, hL, hR⟩ := h.views
  refine ⟨h.before, h.growsL, h.growsR, ?_, ?_, h.adversary, fun i => by simpa using h.live i,
    h.hash, h.freshL, h.freshR, ?_, ?_, ?_, ?_, ?_, len, hb, ?_, ?_⟩
  · intro i e' he'
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 he'
    rw [hst]; exact h.stateL i e he
  · intro i e' he'
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 he'
    rw [hst]; exact h.stateR i e he
  · intro i e' he'
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 he'
    rw [hst, hrun]; exact h.runL i e he
  · intro i e' he'
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 he'
    rw [hst, hrun]; exact h.runR i e he
  · intro i a' b' ha' hb' T hT
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 ha'
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 hb'
    rw [hrun, hrun]; exact h.knownViews i a b ha hb T hT
  · intro i j a' b' ha' hb' T hT hi hj
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 ha'
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 hb'
    rw [hrun, hrun]; exact h.lackedViewsL i j a b ha hb T hT hi hj
  · intro i j a' b' ha' hb' T hT hi hj
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 ha'
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 hb'
    rw [hrun, hrun]; exact h.lackedViewsR i j a b ha hb T hT hi hj
  · intro i a' ha' T hT
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 ha'
    rw [hrun]; exact hL i a ha T hT
  · intro i a' ha' T hT
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 ha'
    rw [hrun]; exact hR i a ha T hT

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Algebra Bit E] in
/-- After the last slice step the claim is the plain inner product. -/
private theorem sliceTarget_last (N : ℕ) (τ : List E) (x y : ℕ → E) :
    sliceTarget N sliceBits τ x y = ∑ k ∈ Finset.range (sliceWidth N), x k * y k := by
  simp [sliceTarget, coinProduct]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
private theorem sliceSound_conv (N : ℕ) (c₀ : Cut C P (World hs C) net.State)
    (x : (net.State × (C.Party → Option (SliceEntry C P E))) × World hs C)
    (hcor : ∀ i ∈ R.D.1, x.1.2 i = none) (coins : SliceCoins R N x)
    (h : SliceSound K R N sliceBits c₀ x) :
    HalvingSound K R N 0 c₀ (mapEntries R.D net (convAt K) x) := by
  intro all live noSplit dev
  rw [mapEntries_eq_map R net _ x hcor] at all
  have all' : ∀ i, i ∉ R.D.1 → (x.1.2 i).isSome := fun i hi => by simpa using all i hi
  obtain ⟨τ, hτ⟩ := coins.2 all'
  have e := h all' live noSplit dev τ hτ
  rw [sliceTarget_last] at e
  rw [mapEntries_eq_map R net _ x hcor]
  simp only [Function.iterate_zero, id, Option.map_map]
  exact e

/-- Local conversion preserves the claim error between the last slice step and the first halving
step. -/
private theorem halvingErrEq_conv (N : ℕ)
    {cL₀ cR₀ : Cut C P (World hs C) net.State}
    {xL xR : (net.State × (C.Party → Option (SliceEntry C P E))) × World hs C}
    {label bound : ℕ}
    (frame : CheckFrame real R pre s (·.1) (·.2.2.2) label bound cL₀ cR₀ xL xR)
    (coinsL : SliceCoins R N xL) (agreeL : SliceAgree R xL) (agreeR : SliceAgree R xR)
    (known : ∀ i a b, xL.1.2 i = some a → xR.1.2 i = some b → ∀ T, KnownTo R.D.1 T →
      a.2.2.1.1 T = b.2.2.1.1 T ∧ a.2.2.1.2.1 T = b.2.2.1.2.1 T)
    (err : SliceErrEq K R N sliceBits cL₀ xL xR) :
    HalvingErrEq K R N 0 cL₀ (mapEntries R.D net (convAt K) xL)
      (mapEntries R.D net (convAt K) xR) := by
  have corL := frame.corruptL real R pre s net
  have corR := frame.corruptR real R pre s net
  intro all hn
  rw [mapEntries_eq_map R net _ xL corL] at all
  have allL : ∀ i, i ∉ R.D.1 → (xL.1.2 i).isSome := fun i hi => by simpa using all i hi
  have allR : ∀ i, i ∉ R.D.1 → (xR.1.2 i).isSome := fun i hi => by
    rw [← frame.live i]; exact allL i hi
  obtain ⟨kAgree, errEq⟩ := err allL hn
  obtain ⟨τ, hτ⟩ := coinsL.2 allL
  refine ⟨⟨fun i => ((xL.1.2 i).map (·.2.2.1.1)).getD 0,
      fun i => ((xL.1.2 i).map (·.2.2.1.2.1)).getD 0, fun i => ((xR.1.2 i).map (·.2.2.1.1)).getD 0,
      fun i => ((xR.1.2 i).map (·.2.2.1.2.1)).getD 0, fun i i' T hi hi' hiT hi'T => ?_,
      fun i a' b' ha' hb' => ?_⟩, ?_⟩
  · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (allL i hi)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (allL i' hi')
    obtain ⟨a', ha'⟩ := Option.isSome_iff_exists.1 (allR i hi)
    obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.1 (allR i' hi')
    simp only [ha, hb, ha', hb', Option.map_some, Option.getD_some]
    by_cases hT : KnownTo R.D.1 T
    · obtain ⟨e1, e2⟩ := kAgree i i' a b ha hb T hT hiT hi'T
      obtain ⟨k1, k2⟩ := known i a a' ha ha' T hT
      obtain ⟨k1', k2'⟩ := known i' b b' hb hb' T hT
      exact ⟨e1, e2, k1.symm.trans (e1.trans k1'), k2.symm.trans (e2.trans k2')⟩
    · obtain ⟨e1, e2⟩ := agreeL allL i i' a b ha hb T hT hiT hi'T
      obtain ⟨f1, f2⟩ := agreeR allR i i' a' b' ha' hb' T hT hiT hi'T
      exact ⟨e1, e2, f1, f2⟩
  · obtain ⟨a, ha, rfl⟩ := mapEntries_some R net _ xL ha'
    obtain ⟨b, hb, rfl⟩ := mapEntries_some R net _ xR hb'
    simp only [ha, hb, Option.map_some, Option.getD_some]
    exact ⟨rfl, rfl, rfl, rfl, known i a b ha hb⟩
  · have e := errEq τ hτ
    rw [sliceTarget_last, sliceTarget_last] at e
    rw [mapEntries_eq_map R net _ xL corL, mapEntries_eq_map R net _ xR corR]
    simp only [Function.iterate_zero, id, Option.map_map]
    exact e

/-- The local `Conv` maps the invariant after the slice steps into the invariant before the
halving steps. -/
theorem sliceInv_conv (N : ℕ) (xL xR : (net.State × (C.Party → Option (SliceEntry C P E))) × World hs C)
    (h : SliceInv real K R pre s N sliceBits xL xR) :
    HalvingInv real K R pre s N 0 (mapEntries R.D net (convAt K) xL)
      (mapEntries R.D net (convAt K) xR) := by
  obtain ⟨cL₀, cR₀, frame, -, coinsL, coinsR, agreeL, agreeR, known, ⟨W, W', agreeW, preW⟩, soundR,
    errEq⟩ := h
  have corL := frame.corruptL real R pre s net
  have corR := frame.corruptR real R pre s net
  refine ⟨cL₀, cR₀, ?_, ⟨fun i => ((xL.1.2 i).map (·.2.2.1.1)).getD 0,
      fun i => ((xL.1.2 i).map (·.2.2.1.2.1)).getD 0, fun i => ((xR.1.2 i).map (·.2.2.1.1)).getD 0,
      fun i => ((xR.1.2 i).map (·.2.2.1.2.1)).getD 0, ?_, ?_⟩,
    ⟨W, W', fun all => agreeW fun i hi => ?_, fun i a' b' ha' hb' => ?_⟩,
    sliceSound_conv K R net N cR₀ xR corR coinsR soundR,
    halvingErrEq_conv real K R pre s net N frame coinsL agreeL agreeR known errEq⟩
  rotate_left 3
  · have h := all i hi
    rw [mapEntries_eq_map R net _ xL corL] at h
    simpa using h
  · obtain ⟨a, ha, rfl⟩ := mapEntries_some R net _ xL ha'
    obtain ⟨b, hb, rfl⟩ := mapEntries_some R net _ xR hb'
    exact preW i a b ha hb
  · simpa only [Nat.add_zero] using
      frame.map real R pre s net (convAt K) (st' := (·.1)) (run' := (·.2.2)) (fun _ => rfl)
        (fun _ => rfl)
  · intro all i j T hT hi hj
    rw [mapEntries_eq_map R net _ xL corL] at all
    have allL : ∀ i, i ∉ R.D.1 → (xL.1.2 i).isSome := fun i hi => by simpa using all i hi
    have allR : ∀ i, i ∉ R.D.1 → (xR.1.2 i).isSome := fun i hi => by
      rw [← frame.live i]; exact allL i hi
    have hon : ∀ k, k ∈ C.holders T → k ∉ R.D.1 := fun k hk hD => hT ⟨k, hD, hk⟩
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (allL i (hon i hi))
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (allL j (hon j hj))
    obtain ⟨a', ha'⟩ := Option.isSome_iff_exists.1 (allR i (hon i hi))
    obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.1 (allR j (hon j hj))
    have eL := agreeL allL i j a b ha hb T hT hi hj
    have eR := agreeR allR i j a' b' ha' hb' T hT hi hj
    simp only [ha, hb, ha', hb', Option.map_some, Option.getD_some]
    exact ⟨eL.1, eL.2, eR.1, eR.2⟩
  · intro i a' b' ha' hb'
    obtain ⟨a, ha, rfl⟩ := mapEntries_some R net _ xL ha'
    obtain ⟨b, hb, rfl⟩ := mapEntries_some R net _ xR hb'
    simp only [ha, hb, Option.map_some, Option.getD_some]
    exact ⟨rfl, rfl, rfl, rfl, known i a b ha hb⟩

end Conv

section First

/-- A transport with no error to a weaker relation, and a bad event of the right run with
probability at most `ε`, give a transport with the error `ε`. -/
theorem transports_of_bad {α β : Type} {ε : ℝ≥0∞} {Rel Rel' : α → β → Prop} {x : ProbComp α}
    {y : ProbComp β} (Bad : β → Prop) (h : Transports 0 Rel' x y)
    (hbad : Pr{let b ← y}[Bad b] ≤ ε) (hRel : ∀ a b, Rel' a b → ¬ Bad b → Rel a b) :
    Transports ε Rel x y := fun p q hpq => by
  have e := h p (fun b => q b ∨ Bad b) fun a b hab hp => by
    by_cases hb : Bad b
    · exact Or.inr hb
    · exact Or.inl (hpq a b (hRel a b hab hb) hp)
  rw [add_zero] at e
  exact e.trans ((prEvent_or_le y q Bad).trans (by gcongr))

variable [Field E] [Algebra Bit E] (K : Constants C E) (R : Run C P) {σ : Type}

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The interpolation at the honest operators reads only the shares of the honest operators. -/
theorem interpolate_honest_congr (D : Finset C.Party) (f g : C.Party → E) (x : E)
    (h : ∀ i, i ∉ D → f i = g i) : interpolate K D f x = interpolate K D g x := by
  unfold interpolate
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [List.mem_toFinset] at hl
  rw [h l (of_decide_eq_true (List.mem_filter.1 (List.mem_of_mem_take hl)).2)]

/-- The bad event of the first coin. The coins `τ` make the claim of the first slice right for
the copies of the states `st` (Goyal and Song, Protocol 13, the claim before the first slice). -/
def firstBad (N : ℕ) (st : C.Party → Option (ExecState C P)) (τ : List E) : Prop :=
  soundInitialBad K R.D N (fun i => ((st i).map fun a => liftedPart a.tuples (·.x)).getD 0)
    (fun i => ((st i).map fun a => liftedPart a.tuples (·.y)).getD 0)
    (fun i => ((st i).map fun a => liftedPart a.tuples (·.z)).getD 0) τ

/-- **Initial slice error.** Subtract the target of the first slice from its claim under the coins
`τ`, as in Goyal and Song, Protocol 13. -/
private def firstError (N : ℕ) (st : C.Party → Option (ExecState C P)) (τ : List E) : E :=
  interpolate K R.D.1 (fun i => conv K (localContext i)
      (claimOf K τ N (((st i).map fun a => liftedPart a.tuples (·.z)).getD 0)) 0) 0 -
    ∑ k ∈ Finset.range (sliceLen N 0), sliceWeight τ N 0 k *
      interpolate K R.D.1 (fun i => conv K (localContext i)
        (fun T k => wordWeightOf K τ N k *
          (((st i).map fun a => liftedPart a.tuples (·.x)).getD 0) T k) k) 0 *
      interpolate K R.D.1 (fun i => conv K (localContext i)
        (((st i).map fun a => liftedPart a.tuples (·.y)).getD 0) k) 0

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The bad event of the first coin is a zero error of the first claim. -/
private theorem firstBad_iff_error (N : ℕ) (st : C.Party → Option (ExecState C P)) (τ : List E) :
    firstBad K R N st τ ↔ firstError K R N st τ = 0 := by
  unfold firstBad soundInitialBad firstError
  exact sub_eq_zero.symm

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- After the first coin, when each honest operator is live with the coins `τ`, the claim of the
first slice minus its target on the values of the honest shares is the error of the first claim. -/
private theorem sliceErr_initial (N : ℕ) (c₀ : Cut C P (World hs C) σ)
    (x : (σ × (C.Party → Option (SliceEntry C P E))) × World hs C)
    (hstate : ∀ i e, x.1.2 i = some e → c₀.1.2 i = some e.1)
    (hself : ∀ i a, c₀.1.2 i = some a → a.ctx.self = i)
    (hinit : ∀ i e, x.1.2 i = some e → e.2.2.1 = sliceInit K N e.1 e.2.1)
    (all : ∀ i, i ∉ R.D.1 → (x.1.2 i).isSome) (τ : List E)
    (hτ : ∀ i e, x.1.2 i = some e → e.2.1 = τ) :
    honestValue K R (fun i => (x.1.2 i).map (·.2.2.1.2.2)) -
        sliceTarget N 0 τ
          (fun k => honestValue K R fun i => (x.1.2 i).map fun e => conv K e.1.ctx e.2.2.1.1 k)
          (fun k => honestValue K R fun i => (x.1.2 i).map fun e => conv K e.1.ctx e.2.2.1.2.1 k) =
      firstError K R N c₀.1.2 τ := by
  have key : ∀ (f : SliceEntry C P E → E) (G : C.Party → E),
      (∀ i e, x.1.2 i = some e → f e = G i) →
      honestValue K R (fun i => (x.1.2 i).map f) = interpolate K R.D.1 G 0 := fun f G hfG =>
    interpolate_honest_congr K R.D.1 _ _ 0 fun i hi => by
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (all i hi)
      dsimp only
      rw [he, Option.map_some, Option.getD_some, hfG i e he]
  have hctx : ∀ i e, x.1.2 i = some e → conv K e.1.ctx = conv K (localContext i) := fun i e he => by
    have hs := hself i e.1 (hstate i e he)
    funext v g
    simp only [conv, hs]
    rfl
  have part : ∀ i e (p : Tuple C → Shares C Bit), x.1.2 i = some e →
      liftedPart e.1.tuples p = ((c₀.1.2 i).map fun a => liftedPart (E := E) a.tuples p).getD 0 :=
    fun i e p he => by rw [hstate i e he, Option.map_some, Option.getD_some]
  have hz := key (·.2.2.1.2.2) (fun i => conv K (localContext i)
      (claimOf K τ N (((c₀.1.2 i).map fun a => liftedPart a.tuples (·.z)).getD 0)) 0)
    fun i e he => by
      rw [hinit i e he, hτ i e he]
      dsimp only [sliceInit]
      rw [hctx i e he, part i e (·.z) he]
  have hx := fun k => key (fun e => conv K e.1.ctx e.2.2.1.1 k) (fun i => conv K (localContext i)
      (fun T k => wordWeightOf K τ N k *
        (((c₀.1.2 i).map fun a => liftedPart a.tuples (·.x)).getD 0) T k) k)
    fun i e he => by
      rw [hinit i e he, hτ i e he]
      dsimp only [sliceInit]
      rw [hctx i e he, part i e (·.x) he]
  have hy := fun k => key (fun e => conv K e.1.ctx e.2.2.1.2.1 k) (fun i => conv K (localContext i)
      (((c₀.1.2 i).map fun a => liftedPart a.tuples (·.y)).getD 0) k)
    fun i e he => by
      rw [hinit i e he]
      dsimp only [sliceInit]
      rw [hctx i e he, part i e (·.y) he]
  unfold firstError
  rw [hz]
  congr 1
  unfold sliceTarget
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only
  rw [hx k, hy k]
  rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- After the first coin, a coin outside the bad event of the first coin gives the soundness of
the first slice. -/
private theorem sliceSound_first (N : ℕ) (c₀ : Cut C P (World hs C) σ)
    (x : (σ × (C.Party → Option (SliceEntry C P E))) × World hs C)
    (hstate : ∀ i e, x.1.2 i = some e → c₀.1.2 i = some e.1)
    (hself : ∀ i a, c₀.1.2 i = some a → a.ctx.self = i)
    (hinit : ∀ i e, x.1.2 i = some e → e.2.2.1 = sliceInit K N e.1 e.2.1)
    (good : (∀ i, i ∉ R.D.1 → (x.1.2 i).isSome) → AllLive R.D c₀.1.2 → NoSplit c₀.1.2 →
      (∃ k g, deviation R.D c₀.1.2 k g ≠ 0) → ∀ τ : List E,
      (∀ i e, x.1.2 i = some e → e.2.1 = τ) → ¬ firstBad K R N c₀.1.2 τ) :
    SliceSound K R N 0 c₀ x := by
  intro all hl hn hd τ hτ h
  refine good all hl hn hd τ hτ ((firstBad_iff_error K R N c₀.1.2 τ).2 ?_)
  rw [← sliceErr_initial K R N c₀ x hstate hself hinit all τ hτ, h, sub_self]

/-- The PRSS draws of elements with no pad are equal in the two runs. -/
theorem checkDraws_transports (real : Hash C (OracleComp (unifSpec + hs))) (ρ idx : ℕ)
    (cL cR : World hs C) (i : C.Party) (count : ℕ) (wL wR : World hs C)
    (inv : DrawInv R.D R.keyL R.keyR ρ idx (fun _ _ => 0) cL cR wL wR) :
    Transports 0
      (fun a b : PrssOutput C E × World hs C =>
        a.1 = b.1 ∧ DrawInv R.D R.keyL R.keyR ρ idx (fun _ _ => 0) cL cR a.2 b.2)
      ((simulateQ worldImpl (checkDraws (hiddenHash real R.D) K
        (contextOf i (keysOn R.param R.dealing.seed R.dealing.pair i)) idx count ρ)).run wL)
      ((simulateQ worldImpl (checkDraws (hiddenHash real R.D) K
        (contextOf i (keysOn R.param R.emuSeeds R.emuPairs i)) idx count ρ)).run wR) := by
  refine ThresholdLeanXmss.Mpc.transports_mono le_rfl ?_
    (elementDraws_transports real K R ρ idx (fun _ _ => 0) cL cR i count wL wR inv)
  rintro a b ⟨⟨hT, hP⟩, h2⟩
  have zero : ∀ n g, elementPad R.D (fun _ _ => 0) n count g = 0 := fun n g => by
    funext b
    simp [elementPad]
  refine ⟨Prod.ext (funext fun T => funext fun g => K.encode.injective ?_)
    (funext fun j => funext fun g => K.encode.injective ?_), h2⟩
  · have h := hT T g
    split_ifs at h <;> simpa [zero] using h
  · have h := hP j g
    split_ifs at h <;> simpa [zero] using h

/-- The draws of the first coin of all operators are equal in the two runs. -/
private theorem firstLocals_transports (real : Hash C (OracleComp (unifSpec + hs))) {pre : Program P}
    {s : Sym} {cL cR : Cut C P (World hs C) σ} (rel : Related real R pre s cL cR)
    (window : R.window (R.label pre)) (N : ℕ) {α : Type} (out : ExecState C P → PrssOutput C E → Mail C E)
    (post : ExecState C P → PrssOutput C E → Mail C E →
      OracleComp (unifSpec + StreamWorld hs C) (Option α)) :
    Transports 0
      (fun x y : (C.Party → Option (PrssOutput C E)) × World hs C =>
        (∀ i, (x.1 i = none ↔ (i ∈ R.D.1 ∨ cL.1.2 i = none)) ∧ (y.1 i = none ↔ x.1 i = none) ∧
          ∀ rL rR, x.1 i = some rL → y.1 i = some rR → rL = rR) ∧
        DrawInv R.D R.keyL R.keyR (R.label pre) 1 (fun _ _ => 0) cL.2 cR.2 x.2 y.2)
      ((OverPermutation.sequenceFin (roundLocal worldRoles R.D (cutRound
        (fun a => checkDraws (hiddenHash real R.D) K a.ctx 1 ((coins N + Nat.clog 2 (viewBitsOf N))) a.run.label) out post
          cL.1.2).1)).run cL.2)
      ((OverPermutation.sequenceFin (roundLocal worldRoles R.D (cutRound
        (fun a => checkDraws (hiddenHash real R.D) K a.ctx 1 ((coins N + Nat.clog 2 (viewBitsOf N))) a.run.label) out post
          cR.1.2).1)).run cR.2) :=
  roundLocals_transports real R rel window 1 (fun _ _ => 0) _ out post (fun _ x y => x = y)
    fun i a b _ ha hb wL wR inv => by
      have sa := rel.scheduleL i a ha
      have sb := rel.scheduleR i b hb
      simp only [sa.1, sb.1, sa.2.2.2.2.2.2.2.1, sb.2.2.2.2.2.2.2.1]
      exact checkDraws_transports K R real (R.label pre) 1 cL.2 cR.2 i ((coins N + Nat.clog 2 (viewBitsOf N))) wL wR inv

/-- The message of the first coin is the `OpenSh` of the drawn coins. -/
def firstOut (N : ℕ) (a : ExecState C P) (rz : PrssOutput C E) : Mail C E :=
  openShOut a.ctx (conv K a.ctx rz.1) ((coins N + Nat.clog 2 (viewBitsOf N)))

/-- The new entry after the first coin has the opened coins with their test, and the vectors and
the claim of the first slice. -/
def firstPost (N : ℕ) (a : ExecState C P) (rz : PrssOutput C E) (inbox : Mail C E) :
    Option (SliceEntry C P E) :=
  if openShOk K a.ctx (conv K a.ctx rz.1) ((coins N + Nat.clog 2 (viewBitsOf N))) inbox ∧
      ∀ b < sliceBits, (vector ((coins N + Nat.clog 2 (viewBitsOf N))) (openShValue K a.ctx (conv K a.ctx rz.1) inbox)).getD b 0 ≠ 0
  then some (a, vector ((coins N + Nat.clog 2 (viewBitsOf N))) (openShValue K a.ctx (conv K a.ctx rz.1) inbox),
    sliceInit K N a (vector ((coins N + Nat.clog 2 (viewBitsOf N))) (openShValue K a.ctx (conv K a.ctx rz.1) inbox)),
    ({ a.run with label := a.run.label + 1 } : RunState C))
  else none

/-- The draws of the first coin at the state `a`. -/
abbrev firstLoc (real : Hash C (OracleComp (unifSpec + hs))) (N : ℕ) (a : ExecState C P) :
    OracleComp (unifSpec + StreamWorld hs C) (PrssOutput C E) :=
  checkDraws (hiddenHash real R.D) K a.ctx 1 ((coins N + Nat.clog 2 (viewBitsOf N))) a.run.label

/-- The relation after the draws of the first coin. -/
private def FirstMid (cL : Cut C P (World hs C) σ) (ρ : ℕ) (cL₂ cR₂ : World hs C)
    (x y : (C.Party → Option (PrssOutput C E)) × World hs C) : Prop :=
  (∀ i, (x.1 i = none ↔ (i ∈ R.D.1 ∨ cL.1.2 i = none)) ∧ (y.1 i = none ↔ x.1 i = none) ∧
    ∀ rL rR, x.1 i = some rL → y.1 i = some rR → rL = rR) ∧
  DrawInv R.D R.keyL R.keyR ρ 1 (fun _ _ => 0) cL₂ cR₂ x.2 y.2

/-- With equal draws, the messages of the first coin to the coalition are equal in the two runs. -/
private theorem firstCoinMessages (real : Hash C (OracleComp (unifSpec + hs))) {pre : Program P} {s : Sym}
    {cL cR : Cut C P (World hs C) σ} (rel : Related real R pre s cL cR) (N : ℕ)
    (x y : (C.Party → Option (PrssOutput C E)) × World hs C)
    (mid : FirstMid (E := E) R cL (R.label pre) cL.2 cR.2 x y) :
    roundMessages R.D (firstLoc K R real N) (firstOut K N)
        (fun a rz inbox => pure (firstPost K N a rz inbox)) cL.1.2 x.1 =
      roundMessages R.D (firstLoc K R real N) (firstOut K N)
        (fun a rz inbox => pure (firstPost K N a rz inbox)) cR.1.2 y.1 := by
  funext c' i
  unfold roundMessages
  by_cases h : c' ∈ R.D.1 ∧ i ∉ R.D.1
  · rw [ite_eq_left h, ite_eq_left h]
    obtain ⟨hx, hy, heq⟩ := mid.1 i
    cases hr : x.1 i with
    | none => rw [hy.2 hr]; rfl
    | some r =>
      obtain ⟨r', hr'⟩ := Option.ne_none_iff_exists'.1 fun e => by
        rw [hy.1 e] at hr; cases hr
      obtain rfl := heq r r' hr hr'
      rw [hr']
      have hl : cL.1.2 i ≠ none := fun e => by
        rw [hx.2 (Or.inr e)] at hr; cases hr
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hl
      have hlive := rel.live i
      rw [ha] at hlive
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hlive.symm
      show (cutRound _ _ _ cL.1.2).2.1 i r c' = (cutRound _ _ _ cR.1.2).2.1 i r c'
      simp only [cutRound, ha, hb, firstOut, (rel.scheduleL i a ha).1, (rel.scheduleR i b hb).1]
      rfl
  · rw [ite_eq_right h, ite_eq_right h]

/-- The first coin from a cut with the relation before the check, by the coupling with equal
draws, the network round, and a bad event of the emulated run with probability at most `ε`. The
premises are the relation `Inv` after the round outside the bad event (`dead`, `after`) and the
bound of the bad event (`hbad`). -/
private theorem first_of_after (real : Hash C (OracleComp (unifSpec + hs))) {pre : Program P} {s : Sym}
    (net₀ : NetAdversary hs C E) (N : ℕ) (cL cR : Cut C P (World hs C) net₀.State)
    (rel : Related real R pre s cL cR) (window : R.window (R.label pre)) (ε : ℝ≥0∞)
    (Inv : (net₀.State × (C.Party → Option (SliceEntry C P E))) × World hs C →
      (net₀.State × (C.Party → Option (SliceEntry C P E))) × World hs C → Prop)
    (Bad : (net₀.State × (C.Party → Option (SliceEntry C P E))) × World hs C → Prop)
    (hbad : Pr{let b ← (cutPhase R.D (liftNet net₀) 1 (firstCoinAt (hiddenHash real R.D) K N)
      cR)}[Bad b] ≤ ε)
    (dead : ∀ x y, FirstMid (E := E) R cL (R.label pre) cL.2 cR.2 x y → (∀ i, i ∉ R.D.1 → x.1 i = none) →
      ¬ Bad ((cL.1.1, fun _ => none), y.2) →
        Inv ((cL.1.1, fun _ => none), x.2) ((cL.1.1, fun _ => none), y.2))
    (after : ∀ x y, FirstMid (E := E) R cL (R.label pre) cL.2 cR.2 x y → ∀ state' sent h', x.2.1 ≤ h' →
      ¬ Bad ((state', roundState R.D (firstLoc K R real N) (firstOut K N) (firstPost K N) cR.1.2
          y.1 sent), (h', y.2.2)) →
        Inv ((state', roundState R.D (firstLoc K R real N) (firstOut K N) (firstPost K N) cL.1.2
            x.1 sent), (h', x.2.2))
          ((state', roundState R.D (firstLoc K R real N) (firstOut K N) (firstPost K N) cR.1.2
            y.1 sent), (h', y.2.2))) :
    Transports ε Inv
      (cutPhase R.D (liftNet net₀) 1 (firstCoinAt (hiddenHash real R.D) K N) cL)
      (cutPhase R.D (liftNet net₀) 1 (firstCoinAt (hiddenHash real R.D) K N) cR) := by
  have form : ∀ c : Cut C P (World hs C) net₀.State,
      cutPhase R.D (liftNet net₀) 1 (firstCoinAt (hiddenHash real R.D) K N) c =
        (OverPermutation.sequenceFin (roundLocal worldRoles R.D (cutRound (firstLoc K R real N)
          (firstOut K N) (fun a rz inbox => pure (firstPost K N a rz inbox)) c.1.2).1) >>=
            roundRest R.D (liftNet net₀) (firstLoc K R real N) (firstOut K N)
              (fun a rz inbox => pure (firstPost K N a rz inbox)) c.1.1 c.1.2).run c.2 :=
    fun c => cutPhase_oneRound R.D (liftNet net₀) 0 _ _ _ _
      (fun a => firstCoinAt_eq (hiddenHash real R.D) K N a) c
  rw [form, ← rel.adversary] at hbad
  rw [form, form, ← rel.adversary]
  refine transports_of_bad Bad ?_ hbad (Rel' := fun a b => ∃ x y,
    FirstMid (E := E) R cL (R.label pre) cL.2 cR.2 x y ∧
    (((∀ i, i ∉ R.D.1 → x.1 i = none) ∧ a = ((cL.1.1, fun _ => none), x.2) ∧
        b = ((cL.1.1, fun _ => none), y.2)) ∨
      ∃ state' sent h', x.2.1 ≤ h' ∧
        a = ((state', roundState R.D (firstLoc K R real N) (firstOut K N) (firstPost K N) cL.1.2
          x.1 sent), (h', x.2.2)) ∧
        b = ((state', roundState R.D (firstLoc K R real N) (firstOut K N) (firstPost K N) cR.1.2
          y.1 sent), (h', y.2.2)))) ?_
  · refine ThresholdLeanXmss.Mpc.transports_mono (zero_add (0 : ℝ≥0∞)).le (fun _ _ h => h)
      (transports_bind_run (firstLocals_transports K R real rel window N (firstOut K N)
        (fun a rz inbox => pure (firstPost K N a rz inbox))) fun x y mid => ?_)
    exact ThresholdLeanXmss.Mpc.transports_mono le_rfl (fun a b h => ⟨x, y, mid, h⟩)
      (roundRest_transports R.D net₀ (firstLoc K R real N) (firstOut K N) (firstPost K N)
        cL.1.1 cL.1.2 cR.1.2 x.1 y.1 x.2 y.2
        ⟨fun h i hi => ((mid.1 i).2.1).2 (h i hi), fun h i hi => ((mid.1 i).2.1).1 (h i hi)⟩
        (firstCoinMessages K R real rel N x y mid) mid.2.hash)
  · rintro a b ⟨x, y, mid, ⟨hd, rfl, rfl⟩ | ⟨state', sent, h', hle, rfl, rfl⟩⟩ hb
    · exact dead x y mid hd hb
    · exact after x y mid state' sent h' hle hb

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
/-- Without honest operators, the sum defining each additive error is empty. -/
theorem deviation_of_corrupt (D : Coalition C) (st : C.Party → Option (ExecState C P))
    (hall : ∀ i, i ∈ D.1) (k g : ℕ) : deviation D st k g = 0 := by
  have none : ∀ T, supplier D T = none := fun T =>
    List.find?_eq_none.2 fun i _ => by simp [hall i]
  simp [deviation, total, none]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A cut with no entry has the soundness of each slice step. -/
theorem sliceSound_none (N j : ℕ) (c₀ : Cut C P (World hs C) σ) (state : σ) (w : World hs C) :
    SliceSound K R N j c₀ ((state, fun _ => none), w) := by
  intro all _ _ ⟨k, g, hdev⟩
  exact absurd (deviation_of_corrupt R.D c₀.1.2 (fun i => by_contra fun hi => by simpa using all i hi)
    k g) hdev

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
/-- The stream inputs from the next label on stay new when each new stream input has the label
`ρ`. -/
private theorem freshFrom_next (ρ : ℕ) (c w : World hs C) (hc : FreshFrom R ρ c)
    (hnew : ∀ z, (w.2 z).isSome → (c.2 z).isSome ∨ z.2.1 = ρ) : FreshFrom R (ρ + 1 + 2 * 0) w :=
  fun z hz hwin => by
    rcases hnew z hz with h | h
    · have := hc z h hwin
      omega
    · omega

/-- If the first coin has no honest draw, the empty cuts satisfy the initial slice invariant. -/
private theorem sliceInv_first_dead (real : Hash C (OracleComp (unifSpec + hs))) {pre : Program P} {s : Sym}
    (N : ℕ) {cL cR : Cut C P (World hs C) σ} (rel : Related real R pre s cL cR)
    (x y : (C.Party → Option (PrssOutput C E)) × World hs C)
    (mid : FirstMid (E := E) R cL (R.label pre) cL.2 cR.2 x y) :
    SliceInv real K R pre s N 0 ((cL.1.1, fun _ => none), x.2) ((cL.1.1, fun _ => none), y.2) := by
  have fresh := freshFrom_next (C := C) (hs := hs) R (R.label pre)
  refine ⟨cL, cR,
    { before := rel
      growsL := mid.2.leL
      growsR := mid.2.leR
      stateL := fun i e h => by simp at h
      stateR := fun i e h => by simp at h
      adversary := rfl
      live := fun i => rfl
      hash := mid.2.hash
      freshL := fresh cL.2 x.2 rel.freshL mid.2.newL
      freshR := fresh cR.2 y.2 rel.freshR mid.2.newR
      runL := fun i e h => by simp at h
      runR := fun i e h => by simp at h
      knownViews := fun i a b h => by simp at h
      lackedViewsL := fun i j a b h => by simp at h
      lackedViewsR := fun i j a b h => by simp at h
      views := ⟨fun _ => 0, fun _ => Nat.zero_le _, fun i a h => by simp at h,
        fun i a h => by simp at h⟩ },
    fun i a b h => by simp at h, ⟨fun i e h => by simp at h, fun _ => ⟨[], fun i e h => by simp at h⟩⟩,
    ⟨fun i e h => by simp at h, fun _ => ⟨[], fun i e h => by simp at h⟩⟩,
    fun _ i j a b h => by simp at h, fun _ i j a b h => by simp at h, fun i a b h => by simp at h,
    ⟨fun _ => 0, fun _ => 0, fun _ _ _ _ _ _ _ => ⟨rfl, rfl⟩, fun i a b h => by simp at h⟩,
    sliceSound_none K R N 0 cR cL.1.1 y.2, fun _ _ => ⟨fun i i' a b h => by simp at h, fun _ _ => rfl⟩⟩

/-- The invariant outside the first coin's bad event and the bound on that event give the initial
slice step. -/
private theorem sliceInv_first_of_after (real : Hash C (OracleComp (unifSpec + hs))) {pre : Program P}
    {s : Sym} (net₀ : NetAdversary hs C E) (N : ℕ) (cL cR : Cut C P (World hs C) net₀.State)
    (rel : Related real R pre s cL cR) (window : R.window (R.label pre)) (ε : ℝ≥0∞)
    (Bad : (net₀.State × (C.Party → Option (SliceEntry C P E))) × World hs C → Prop)
    (hbad : Pr{let b ← (cutPhase R.D (liftNet net₀) 1 (firstCoinAt (hiddenHash real R.D) K N)
      cR)}[Bad b] ≤ ε)
    (after : ∀ x y, FirstMid (E := E) R cL (R.label pre) cL.2 cR.2 x y → ∀ state' sent h', x.2.1 ≤ h' →
      ¬ Bad ((state', roundState R.D (firstLoc K R real N) (firstOut K N) (firstPost K N) cR.1.2
          y.1 sent), (h', y.2.2)) →
        SliceInv real K R pre s N 0
          ((state', roundState R.D (firstLoc K R real N) (firstOut K N) (firstPost K N) cL.1.2
            x.1 sent), (h', x.2.2))
          ((state', roundState R.D (firstLoc K R real N) (firstOut K N) (firstPost K N) cR.1.2
            y.1 sent), (h', y.2.2))) :
    Transports ε (SliceInv real K R pre s N 0)
      (cutPhase R.D (liftNet net₀) 1 (firstCoinAt (hiddenHash real R.D) K N) cL)
      (cutPhase R.D (liftNet net₀) 1 (firstCoinAt (hiddenHash real R.D) K N) cR) :=
  first_of_after K R real net₀ N cL cR rel window ε _ Bad hbad
    (fun x y mid _ _ => sliceInv_first_dead K R real N rel x y mid) after

/-- The new entries after the first coin. -/
abbrev firstState (real : Hash C (OracleComp (unifSpec + hs))) (N : ℕ)
    (st : C.Party → Option (ExecState C P)) (rs : C.Party → Option (PrssOutput C E))
    (sent : C.Party → C.Party → Option (Msg E)) : C.Party → Option (SliceEntry C P E) :=
  roundState R.D (firstLoc K R real N) (firstOut K N) (firstPost K N) st rs sent

/-- The inbox of operator `j` in the round of the first coin. -/
private abbrev firstInbox (real : Hash C (OracleComp (unifSpec + hs))) (N : ℕ)
    (st : C.Party → Option (ExecState C P)) (rs : C.Party → Option (PrssOutput C E))
    (sent : C.Party → C.Party → Option (Msg E)) (j : C.Party) : Mail C E :=
  roundInbox R.D sent (fun k => roundStep ((cutRound (firstLoc K R real N) (firstOut K N)
    (fun a rz inbox => pure (firstPost K N a rz inbox)) st).2.1 k) ((cutRound (firstLoc K R real N)
      (firstOut K N) (fun a rz inbox => pure (firstPost K N a rz inbox)) st).2.2 k) (rs k)) j

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The last local step of the first coin reads the context only through the operator. -/
private theorem firstPost_self (N : ℕ) (a b : ExecState C P) (hself : a.ctx.self = b.ctx.self)
    (r : PrssOutput C E) (inbox : Mail C E) :
    (firstPost K N a r inbox).isSome = (firstPost K N b r inbox).isSome ∧
      ∀ eL eR, firstPost K N a r inbox = some eL → firstPost K N b r inbox = some eR →
        eL.2.1 = eR.2.1 := by
  have e1 : conv K a.ctx r.1 = conv K b.ctx r.1 := by
    funext g
    simp only [conv, hself]
  have e2 : ∀ v, openShValue K a.ctx v inbox = openShValue K b.ctx v inbox := fun v => by
    funext g
    simp only [openShValue, openShShare, hself]
  have e3 : ∀ v c, openShOk K a.ctx v c inbox ↔ openShOk K b.ctx v c inbox := fun v c => by
    simp only [openShOk, openShShare, hself]
  unfold firstPost
  rw [e1, e2]
  simp only [e3]
  split_ifs <;> simp_all

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- An entry of the first coin has the state, the coins with their test, the vectors and the
claim of the first slice, and the next label. -/
private theorem firstPost_some (N : ℕ) (a : ExecState C P) (r : PrssOutput C E) (inbox : Mail C E)
    (e : SliceEntry C P E) (h : firstPost K N a r inbox = some e) :
    e.1 = a ∧ e.2.2.1 = sliceInit K N a e.2.1 ∧
      e.2.2.2 = ({ a.run with label := a.run.label + 1 } : RunState C) ∧
      e.2.1.length = (coins N + Nat.clog 2 (viewBitsOf N)) ∧ ∀ b < sliceBits, e.2.1.getD b 0 ≠ 0 := by
  unfold firstPost at h
  split_ifs at h with ok
  obtain rfl := Option.some.inj h
  exact ⟨rfl, rfl, rfl, by simp [vector], ok.2⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- An entry after the first coin comes from a state and a draw of an honest operator. -/
private theorem firstState_some (real : Hash C (OracleComp (unifSpec + hs))) (N : ℕ)
    (st : C.Party → Option (ExecState C P)) (rs : C.Party → Option (PrssOutput C E))
    (sent : C.Party → C.Party → Option (Msg E)) (j : C.Party) (e : SliceEntry C P E)
    (h : firstState K R real N st rs sent j = some e) :
    ∃ a r, st j = some a ∧ rs j = some r ∧ firstPost K N a r (firstInbox K R real N st rs sent j) =
      some e := by
  unfold firstState roundState at h
  cases hr : rs j with
  | none => rw [hr] at h; cases h
  | some r =>
    cases hs' : st j with
    | none => rw [hr, hs'] at h; cases h
    | some a =>
      rw [hr, hs'] at h
      dsimp only at h
      split_ifs at h
      exact ⟨a, r, rfl, rfl, h⟩

/-- With equal draws, each operator has an entry after the first coin in the two runs or in none,
with the same coins. -/
private theorem firstState_rel (real : Hash C (OracleComp (unifSpec + hs))) {pre : Program P} {s : Sym}
    {cL cR : Cut C P (World hs C) σ} (rel : Related real R pre s cL cR) (N : ℕ)
    (x y : (C.Party → Option (PrssOutput C E)) × World hs C)
    (mid : FirstMid R cL (R.label pre) cL.2 cR.2 x y) (sent : C.Party → C.Party → Option (Msg E))
    (j : C.Party) :
    (firstState K R real N cL.1.2 x.1 sent j).isSome =
        (firstState K R real N cR.1.2 y.1 sent j).isSome ∧
      ∀ eL eR, firstState K R real N cL.1.2 x.1 sent j = some eL →
        firstState K R real N cR.1.2 y.1 sent j = some eR → eL.2.1 = eR.2.1 := by
  have inbox : roundInbox R.D sent (fun k => roundStep ((cutRound (firstLoc K R real N)
      (firstOut K N) (fun a rz inbox => pure (firstPost K N a rz inbox)) cL.1.2).2.1 k)
      ((cutRound (firstLoc K R real N) (firstOut K N)
        (fun a rz inbox => pure (firstPost K N a rz inbox)) cL.1.2).2.2 k) (x.1 k)) j =
      roundInbox R.D sent (fun k => roundStep ((cutRound (firstLoc K R real N)
      (firstOut K N) (fun a rz inbox => pure (firstPost K N a rz inbox)) cR.1.2).2.1 k)
      ((cutRound (firstLoc K R real N) (firstOut K N)
        (fun a rz inbox => pure (firstPost K N a rz inbox)) cR.1.2).2.2 k) (y.1 k)) j := by
    funext k
    unfold roundInbox
    by_cases hk : k ∈ R.D.1
    · rw [ite_eq_left hk, ite_eq_left hk]
    · rw [ite_eq_right hk, ite_eq_right hk]
      dsimp only
      obtain ⟨hx, hy, heq⟩ := mid.1 k
      cases hr : x.1 k with
      | none => rw [hy.2 hr]; rfl
      | some r =>
        obtain ⟨r', hr'⟩ := Option.ne_none_iff_exists'.1 fun e => by
          rw [hy.1 e] at hr; cases hr
        obtain rfl := heq r r' hr hr'
        rw [hr']
        have hl : cL.1.2 k ≠ none := fun e => by
          rw [hx.2 (Or.inr e)] at hr; cases hr
        obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hl
        have hlive := rel.live k
        rw [ha] at hlive
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hlive.symm
        show (cutRound _ _ _ cL.1.2).2.1 k r j = (cutRound _ _ _ cR.1.2).2.1 k r j
        simp only [cutRound, ha, hb, firstOut, (rel.scheduleL k a ha).1,
          (rel.scheduleR k b hb).1]
        rfl
  unfold firstState roundState
  rw [inbox]
  obtain ⟨hx, hy, heq⟩ := mid.1 j
  cases hr : x.1 j with
  | none =>
    rw [hy.2 hr]
    exact ⟨rfl, fun _ _ h => by cases h⟩
  | some r =>
    obtain ⟨r', hr'⟩ := Option.ne_none_iff_exists'.1 fun e => by
      rw [hy.1 e] at hr; cases hr
    obtain rfl := heq r r' hr hr'
    rw [hr']
    have hl : cL.1.2 j ≠ none := fun e => by
      rw [hx.2 (Or.inr e)] at hr; cases hr
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hl
    have hlive := rel.live j
    rw [ha] at hlive
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hlive.symm
    rw [ha, hb]
    dsimp only
    have hself : a.ctx.self = b.ctx.self := by
      rw [(rel.scheduleL j a ha).1, (rel.scheduleR j b hb).1]
      rfl
    have post := firstPost_self K N a b hself r
    split_ifs
    · exact ⟨rfl, fun _ _ h => by cases h⟩
    · exact ⟨rfl, fun _ _ h => by cases h⟩
    · exact post _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- An entry after the first coin has the state of its operator, the vectors and the claim of the
first slice, the next label, and coins with their test. -/
theorem firstState_entry (real : Hash C (OracleComp (unifSpec + hs))) (N : ℕ)
    (st : C.Party → Option (ExecState C P)) (rs : C.Party → Option (PrssOutput C E))
    (sent : C.Party → C.Party → Option (Msg E)) (i : C.Party) (e : SliceEntry C P E)
    (h : firstState K R real N st rs sent i = some e) :
    st i = some e.1 ∧ e.2.2.1 = sliceInit K N e.1 e.2.1 ∧
      e.2.2.2 = ({ e.1.run with label := e.1.run.label + 1 } : RunState C) ∧
      e.2.1.length = (coins N + Nat.clog 2 (viewBitsOf N)) ∧ ∀ b < sliceBits, e.2.1.getD b 0 ≠ 0 := by
  obtain ⟨a, r, ha, _, hp⟩ := firstState_some K R real N st rs sent i e h
  obtain ⟨rfl, h2, h3, h4, h5⟩ := firstPost_some K N a r _ e hp
  exact ⟨ha, h2, h3, h4, h5⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Two lists of tuples with the same part at `T` and the same counts give the same lifted part
at `T`. -/
private theorem liftedPart_congr (T : C.Term) (part : Tuple C → Shares C Bit) (l l' : List (Tuple C))
    (h : List.Forall₂ (fun τ τ' : Tuple C => part τ T = part τ' T ∧ τ.count = τ'.count) l l') :
    liftedPart (E := E) l part T = liftedPart l' part T := by
  have flat : l.flatMap (fun τ => vector τ.count fun g => algebraMap Bit E (part τ T g)) =
      l'.flatMap (fun τ => vector τ.count fun g => algebraMap Bit E (part τ T g)) := by
    induction h with
    | nil => rfl
    | cons hh _ ih => simp only [List.flatMap_cons, ih, hh.1, hh.2]
  funext k
  unfold liftedPart
  rw [flat]

/-- A relation of two lists with equal images under `f` holds with the equality of the images at
each position. -/
private theorem forall₂_map_eq {α β : Type} {Q : α → α → Prop} (f : α → β) :
    ∀ {l l' : List α}, List.Forall₂ Q l l' → l.map f = l'.map f →
      List.Forall₂ (fun a b => Q a b ∧ f a = f b) l l'
  | _, _, .nil, _ => .nil
  | _, _, .cons hh rest, e => by
    simp only [List.map_cons, List.cons.injEq] at e
    exact .cons ⟨hh, e.1⟩ (forall₂_map_eq f rest e.2)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Two states with one copy of `T` and the same counts have the same first vectors at `T`. -/
private theorem sliceInit_congr (N : ℕ) (τ : List E) (T : C.Term) (a b : ExecState C P)
    (same : SameAt T a b) (counts : a.tuples.map (·.count) = b.tuples.map (·.count)) :
    (sliceInit K N a τ).1 T = (sliceInit K N b τ).1 T ∧
      (sliceInit K N a τ).2.1 T = (sliceInit K N b τ).2.1 T := by
  have tuples := forall₂_map_eq (·.count) same.2.1 counts
  have px : liftedPart (E := E) a.tuples (·.x) T = liftedPart b.tuples (·.x) T :=
    liftedPart_congr T _ _ _ (tuples.imp fun _ _ h => ⟨h.1.1, h.2⟩)
  have py : liftedPart (E := E) a.tuples (·.y) T = liftedPart b.tuples (·.y) T :=
    liftedPart_congr T _ _ _ (tuples.imp fun _ _ h => ⟨h.1.2.1, h.2⟩)
  unfold sliceInit
  dsimp only
  refine ⟨funext fun k => ?_, py⟩
  rw [px]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Two states with one copy of `T` and the same counts have the same lifted `z` at `T`. -/
private theorem liftedPart_z_congr (T : C.Term) (a b : ExecState C P) (same : SameAt T a b)
    (counts : a.tuples.map (·.count) = b.tuples.map (·.count)) :
    liftedPart (E := E) a.tuples (·.z) T = liftedPart b.tuples (·.z) T :=
  liftedPart_congr T _ _ _ ((forall₂_map_eq (·.count) same.2.1 counts).imp fun _ _ h => ⟨h.1.2.2, h.2⟩)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The claim of the check at a term reads only the sharing at that term. -/
private theorem claimOf_congr (τ : List E) (N : ℕ) (Z Z' : Shares C E) (T : C.Term) (h : Z T = Z' T) :
    claimOf K τ N Z T = claimOf K τ N Z' T := by
  funext g
  simp only [claimOf, h]

/-- A common first coin in each run when all honest operators are live, together with soundness in
the emulated run, gives the initial slice invariant. -/
private theorem sliceInv_first_after (real : Hash C (OracleComp (unifSpec + hs))) {pre : Program P}
    {s : Sym} (hst : s.stage = .rerandomized) (N : ℕ) {cL cR : Cut C P (World hs C) σ}
    (rel : Related real R pre s cL cR) (x y : (C.Party → Option (PrssOutput C E)) × World hs C)
    (mid : FirstMid R cL (R.label pre) cL.2 cR.2 x y) (state' : σ)
    (sent : C.Party → C.Party → Option (Msg E)) (h' : hs.QueryCache) (hle : x.2.1 ≤ h')
    (coinL : (∀ i, i ∉ R.D.1 → (firstState K R real N cL.1.2 x.1 sent i).isSome) →
      ∃ τ : List E, ∀ i e, firstState K R real N cL.1.2 x.1 sent i = some e → e.2.1 = τ)
    (coinR : (∀ i, i ∉ R.D.1 → (firstState K R real N cR.1.2 y.1 sent i).isSome) →
      ∃ τ : List E, ∀ i e, firstState K R real N cR.1.2 y.1 sent i = some e → e.2.1 = τ)
    (soundR : SliceSound K R N 0 cR ((state', firstState K R real N cR.1.2 y.1 sent), (h', y.2.2)))
    (errEq : SliceErrEq K R N 0 cL ((state', firstState K R real N cL.1.2 x.1 sent), (h', x.2.2))
      ((state', firstState K R real N cR.1.2 y.1 sent), (h', y.2.2))) :
    SliceInv real K R pre s N 0 ((state', firstState K R real N cL.1.2 x.1 sent), (h', x.2.2))
      ((state', firstState K R real N cR.1.2 y.1 sent), (h', y.2.2)) := by
  have entry := fun st rs => firstState_entry K R real N st rs sent
  have grows : ∀ (c w : World hs C), c ≤ w → w.1 ≤ h' → c ≤ (h', w.2) := fun c w hcw hw =>
    Prod.le_def.2 ⟨(Prod.le_def.1 hcw).1.trans hw, (Prod.le_def.1 hcw).2⟩
  have runOf : ∀ (c : Cut C P (World hs C) σ) (sch : ∀ i a, c.1.2 i = some a → a.run.label = R.label pre)
      (rs : C.Party → Option (PrssOutput C E)) (i : C.Party) (e : SliceEntry C P E),
      firstState K R real N c.1.2 rs sent i = some e →
      e.2.2.2.label = R.label pre + 1 + 2 * 0 ∧ e.2.2.2.tag = e.1.run.tag ∧
        ∀ T, e.1.run.history T <+: e.2.2.2.history T := by
    intro c sch rs i e h
    obtain ⟨ha, _, h3, _⟩ := entry c.1.2 rs i e h
    rw [h3]
    exact ⟨by simp [sch i e.1 ha], rfl, fun T => List.prefix_refl _⟩
  have schL : ∀ i a, cL.1.2 i = some a → a.run.label = R.label pre := fun i a ha =>
    (rel.scheduleL i a ha).2.2.2.2.2.2.2.1
  have schR : ∀ i a, cR.1.2 i = some a → a.run.label = R.label pre := fun i a ha =>
    (rel.scheduleR i a ha).2.2.2.2.2.2.2.1
  have hist : ∀ (st : C.Party → Option (ExecState C P)) (rs : C.Party → Option (PrssOutput C E))
      (i : C.Party) (e : SliceEntry C P E), firstState K R real N st rs sent i = some e →
      st i = some e.1 ∧ e.2.2.2.history = e.1.run.history := fun st rs i e h => by
    obtain ⟨ha, _, h3, _⟩ := entry st rs i e h
    exact ⟨ha, by rw [h3]⟩
  obtain ⟨len, hbound, hlenL, hlenR⟩ := rel.views
  have hb : ∀ T, len T ≤ s.tupleCounts.sum + elementBits * (2 * 0) := fun T => by
    have := hbound T
    unfold Sym.historyBound at this
    rw [ite_eq_right (by rw [hst]; decide)] at this
    omega
  have claimPre : ClaimPre K R (·.1.ctx) (·.2.2.1.2.2) (firstState K R real N cL.1.2 x.1 sent)
      (firstState K R real N cR.1.2 y.1 sent) := by
    refine ⟨fun i => ((firstState K R real N cL.1.2 x.1 sent i).map fun e =>
        claimOf K e.2.1 N (liftedPart e.1.tuples (·.z))).getD 0,
      fun i => ((firstState K R real N cR.1.2 y.1 sent i).map fun e =>
        claimOf K e.2.1 N (liftedPart e.1.tuples (·.z))).getD 0,
      fun all i j T hT hi hj => ?_, fun i a b ha hb => ?_⟩
    · have hon : ∀ k, k ∈ C.holders T → k ∉ R.D.1 := fun k hk hD => hT ⟨k, hD, hk⟩
      have allR : ∀ k, k ∉ R.D.1 → (firstState K R real N cR.1.2 y.1 sent k).isSome := fun k hk => by
        rw [← (firstState_rel K R real rel N x y mid sent k).1]
        exact all k hk
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (all i (hon i hi))
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (all j (hon j hj))
      obtain ⟨a', ha'⟩ := Option.isSome_iff_exists.1 (allR i (hon i hi))
      obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.1 (allR j (hon j hj))
      obtain ⟨τ, hτ⟩ := coinL all
      obtain ⟨τ', hτ'⟩ := coinR allR
      obtain ⟨ha₀, -⟩ := entry _ _ i a ha
      obtain ⟨hb₀, -⟩ := entry _ _ j b hb
      obtain ⟨ha₀', -⟩ := entry _ _ i a' ha'
      obtain ⟨hb₀', -⟩ := entry _ _ j b' hb'
      simp only [ha, hb, ha', hb', Option.map_some, Option.getD_some]
      rw [hτ i a ha, hτ j b hb, hτ' i a' ha', hτ' j b' hb']
      exact ⟨claimOf_congr K τ N _ _ T (liftedPart_z_congr T a.1 b.1
          (rel.lackedL i j a.1 b.1 ha₀ hb₀ T hT hi hj)
          (by rw [(rel.scheduleL i a.1 ha₀).2.2.2.2.1, (rel.scheduleL j b.1 hb₀).2.2.2.2.1])),
        claimOf_congr K τ' N _ _ T (liftedPart_z_congr T a'.1 b'.1
          (rel.lackedR i j a'.1 b'.1 ha₀' hb₀' T hT hi hj)
          (by rw [(rel.scheduleR i a'.1 ha₀').2.2.2.2.1, (rel.scheduleR j b'.1 hb₀').2.2.2.2.1]))⟩
    · obtain ⟨ha₀, ha1, -⟩ := entry _ _ i a ha
      obtain ⟨hb₀, hb1, -⟩ := entry _ _ i b hb
      simp only [ha, hb, Option.map_some, Option.getD_some]
      refine ⟨congrArg (fun p : Shares C E × Shares C E × E => p.2.2) ha1,
        congrArg (fun p : Shares C E × Shares C E × E => p.2.2) hb1, fun T hT => ?_⟩
      rw [(firstState_rel K R real rel N x y mid sent i).2 a b ha hb]
      exact claimOf_congr K b.2.1 N _ _ T (liftedPart_z_congr T a.1 b.1
        (rel.known i a.1 b.1 ha₀ hb₀ T hT)
        (by rw [(rel.scheduleL i a.1 ha₀).2.2.2.2.1, (rel.scheduleR i b.1 hb₀).2.2.2.2.1]))
  refine ⟨cL, cR,
    { before := rel
      growsL := grows cL.2 x.2 mid.2.leL hle
      growsR := grows cR.2 y.2 mid.2.leR (mid.2.hash ▸ hle)
      stateL := fun i e h => (entry _ _ i e h).1
      stateR := fun i e h => (entry _ _ i e h).1
      adversary := rfl
      live := fun i => (firstState_rel K R real rel N x y mid sent i).1
      hash := rfl
      freshL := freshFrom_next R (R.label pre) cL.2 (h', x.2.2) rel.freshL mid.2.newL
      freshR := freshFrom_next R (R.label pre) cR.2 (h', y.2.2) rel.freshR mid.2.newR
      runL := runOf cL schL x.1
      runR := runOf cR schR y.1
      knownViews := fun i a b ha hb T hT => by
        obtain ⟨ha', hha⟩ := hist _ _ i a ha
        obtain ⟨hb', hhb⟩ := hist _ _ i b hb
        rw [hha, hhb]
        exact (rel.known i a.1 b.1 ha' hb' T hT).2.2.2
      lackedViewsL := fun i j a b ha hb T hT hi hj => by
        obtain ⟨ha', hha⟩ := hist _ _ i a ha
        obtain ⟨hb', hhb⟩ := hist _ _ j b hb
        rw [hha, hhb]
        exact (rel.lackedL i j a.1 b.1 ha' hb' T hT hi hj).2.2.2
      lackedViewsR := fun i j a b ha hb T hT hi hj => by
        obtain ⟨ha', hha⟩ := hist _ _ i a ha
        obtain ⟨hb', hhb⟩ := hist _ _ j b hb
        rw [hha, hhb]
        exact (rel.lackedR i j a.1 b.1 ha' hb' T hT hi hj).2.2.2
      views := ⟨len, hb, fun i a ha T hT => by
          obtain ⟨ha', hha⟩ := hist _ _ i a ha
          rw [hha]
          exact hlenL i a.1 ha' T hT,
        fun i a ha T hT => by
          obtain ⟨ha', hha⟩ := hist _ _ i a ha
          rw [hha]
          exact hlenR i a.1 ha' T hT⟩ },
    fun i a b ha hb => (firstState_rel K R real rel N x y mid sent i).2 a b ha hb,
    ⟨fun i e h => ⟨(entry _ _ i e h).2.2.2.1, (entry _ _ i e h).2.2.2.2⟩, coinL⟩,
    ⟨fun i e h => ⟨(entry _ _ i e h).2.2.2.1, (entry _ _ i e h).2.2.2.2⟩, coinR⟩,
    fun all i j a b ha hb T hT hi hj => ?_, fun all i j a b ha hb T hT hi hj => ?_,
    fun i a b ha hb T hT => ?_, claimPre, soundR, errEq⟩
  · obtain ⟨τ, hτ⟩ := coinL all
    obtain ⟨ha', ha1, -⟩ := entry _ _ i a ha
    obtain ⟨hb', hb1, -⟩ := entry _ _ j b hb
    rw [ha1, hb1, hτ i a ha, hτ j b hb]
    exact sliceInit_congr K N τ T a.1 b.1 (rel.lackedL i j a.1 b.1 ha' hb' T hT hi hj)
      (by rw [(rel.scheduleL i a.1 ha').2.2.2.2.1, (rel.scheduleL j b.1 hb').2.2.2.2.1])
  · obtain ⟨τ, hτ⟩ := coinR all
    obtain ⟨ha', ha1, -⟩ := entry _ _ i a ha
    obtain ⟨hb', hb1, -⟩ := entry _ _ j b hb
    rw [ha1, hb1, hτ i a ha, hτ j b hb]
    exact sliceInit_congr K N τ T a.1 b.1 (rel.lackedR i j a.1 b.1 ha' hb' T hT hi hj)
      (by rw [(rel.scheduleR i a.1 ha').2.2.2.2.1, (rel.scheduleR j b.1 hb').2.2.2.2.1])
  obtain ⟨ha', ha1, -⟩ := entry _ _ i a ha
  obtain ⟨hb', hb1, -⟩ := entry _ _ i b hb
  have hτ := (firstState_rel K R real rel N x y mid sent i).2 a b ha hb
  have same := rel.known i a.1 b.1 ha' hb' T hT
  have counts : a.1.tuples.map (·.count) = b.1.tuples.map (·.count) := by
    rw [(rel.scheduleL i a.1 ha').2.2.2.2.1, (rel.scheduleR i b.1 hb').2.2.2.2.1]
  have tuples := forall₂_map_eq (·.count) same.2.1 counts
  have px : liftedPart (E := E) a.1.tuples (·.x) T = liftedPart b.1.tuples (·.x) T :=
    liftedPart_congr T _ _ _ (tuples.imp fun _ _ h => ⟨h.1.1, h.2⟩)
  have py : liftedPart (E := E) a.1.tuples (·.y) T = liftedPart b.1.tuples (·.y) T :=
    liftedPart_congr T _ _ _ (tuples.imp fun _ _ h => ⟨h.1.2.1, h.2⟩)
  rw [ha1, hb1, hτ]
  unfold sliceInit
  dsimp only
  refine ⟨funext fun k => ?_, py⟩
  rw [px]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- An accepted `OpenSh` of `count` values gives the interpolation of the honest shares at `0`
(the uniqueness of the polynomial of degree `t - 1` through the `t` honest shares). -/
theorem openShValue_eq_interpolate (ctx : Context C) (v : C.Party → ℕ → E) (count : ℕ)
    (inbox : Mail C E)
    (hin : ∀ j, j ∉ R.D.1 → j ≠ ctx.self → inbox j = some (.elements (vector count (v j))))
    (hok : openShOk K ctx (v ctx.self) count inbox) (g : ℕ) (hg : g < count) :
    openShValue K ctx (v ctx.self) inbox g = interpolate K R.D.1 (fun j => v j g) 0 := by
  let P := Lagrange.interpolate (firstParties C) K.point
    (fun j => openShShare ctx (v ctx.self) inbox j g)
  have hP : P.natDegree ≤ C.t - 1 := by
    apply Polynomial.natDegree_le_of_degree_le
    simpa only [card_firstParties] using Lagrange.degree_interpolate_le
      (fun j => openShShare ctx (v ctx.self) inbox j g) K.point.injective.injOn
        (s := firstParties C)
  have h0 : P.eval 0 = openShValue K ctx (v ctx.self) inbox g := eval_interpolate_first K _ 0
  rw [← h0, interpolate_honest_polynomial K R.D P hP _ fun j hj => ?_]
  rw [show P.eval (K.point j) = _ from eval_interpolate_first K _ (K.point j), ← hok j g hg]
  by_cases he : j = ctx.self
  · subst j
    simp [openShShare]
  · simp only [openShShare, he, ite_false, hin j hj he, Msg.elementAt, vector]
    simp [hg]

/-- **First coin.** Interpolate the honest converted shares of the draws. -/
def firstCoin (N : ℕ) (st : C.Party → Option (ExecState C P))
    (rs : C.Party → Option (PrssOutput C E)) : List E :=
  vector ((coins N + Nat.clog 2 (viewBitsOf N))) fun g => interpolate K R.D.1 (fun j => (match st j, rs j with
    | some a, some r => conv K a.ctx r.1
    | _, _ => 0) g) 0

/-- When each honest operator has an entry after the first coin, each entry has the coin
`firstCoin` of the draws. -/
theorem firstState_coin_eq
    {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
    {C : Committee} {E : Type} {P : Type} [Field E] [Algebra Bit E] (K : Constants C E)
    (R : Run C P) (real : Hash C (OracleComp (unifSpec + hs))) (N : ℕ)
    (st : C.Party → Option (ExecState C P)) (rs : C.Party → Option (PrssOutput C E))
    (sent : C.Party → C.Party → Option (Msg E)) (hself : ∀ i a, st i = some a → a.ctx.self = i)
    (all : ∀ i, i ∉ R.D.1 → (firstState K R real N st rs sent i).isSome) :
    ∀ i e, firstState K R real N st rs sent i = some e → e.2.1 = firstCoin K R N st rs := by
  let v : C.Party → ℕ → E := fun j => match st j, rs j with
    | some a, some r => conv K a.ctx r.1
    | _, _ => 0
  intro i e h
  have live : ∀ j, j ∉ R.D.1 → ∃ a r, st j = some a ∧ rs j = some r := fun j hj => by
    obtain ⟨e', he'⟩ := Option.isSome_iff_exists.1 (all j hj)
    obtain ⟨a, r, ha, hr, -⟩ := firstState_some K R real N st rs sent j e' he'
    exact ⟨a, r, ha, hr⟩
  obtain ⟨a, r, ha, hr, hp⟩ := firstState_some K R real N st rs sent i e h
  have hi : i ∉ R.D.1 := by
    unfold firstState roundState at h
    rw [hr, ha] at h
    dsimp only at h
    split_ifs at h with hD
    exact hD
  unfold firstPost at hp
  split_ifs at hp with ok
  obtain rfl := Option.some.inj hp
  have hvi : v a.ctx.self = conv K a.ctx r.1 := by
    show (match st a.ctx.self, rs a.ctx.self with
      | some a, some r => conv K a.ctx r.1
      | _, _ => 0) = _
    rw [hself i a ha, ha, hr]
  have hin : ∀ j, j ∉ R.D.1 → j ≠ a.ctx.self →
      firstInbox K R real N st rs sent i j = some (.elements (vector ((coins N + Nat.clog 2 (viewBitsOf N))) (v j))) := by
    intro j hj hne
    obtain ⟨b, rb, hb, hrb⟩ := live j hj
    have hvj : v j = conv K b.ctx rb.1 := by
      show (match st j, rs j with
        | some a, some r => conv K a.ctx r.1
        | _, _ => 0) = _
      rw [hb, hrb]
    have hji : i ≠ b.ctx.self := by
      rw [hself j b hb, ← hself i a ha]
      exact Ne.symm hne
    show (if j ∈ R.D.1 then _ else _) = _
    rw [ite_eq_right hj]
    simp only [hrb, roundStep, cutRound, hb, firstOut, hvj]
    show openShOut b.ctx (conv K b.ctx rb.1) ((coins N + Nat.clog 2 (viewBitsOf N))) i = _
    simp [openShOut, hji]
  dsimp only
  simp only [vector]
  refine List.map_congr_left fun g hg => ?_
  have := openShValue_eq_interpolate K R a.ctx v ((coins N + Nat.clog 2 (viewBitsOf N))) _ hin (hvi ▸ ok.1) g
    (List.mem_range.1 hg)
  rw [hvi] at this
  exact this

/-- When each honest operator has an entry after the first coin, the entries have one coin, the
interpolation of the honest shares of the drawn coins. -/
private theorem firstState_coin (real : Hash C (OracleComp (unifSpec + hs))) (N : ℕ)
    (st : C.Party → Option (ExecState C P)) (rs : C.Party → Option (PrssOutput C E))
    (sent : C.Party → C.Party → Option (Msg E)) (hself : ∀ i a, st i = some a → a.ctx.self = i)
    (all : ∀ i, i ∉ R.D.1 → (firstState K R real N st rs sent i).isSome) :
    ∃ τ : List E, ∀ i e, firstState K R real N st rs sent i = some e → e.2.1 = τ :=
  ⟨_, firstState_coin_eq K R real N st rs sent hself all⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
private theorem SameAt.symm {T : C.Term} {a b : ExecState C P} (h : SameAt T a b) : SameAt T b a :=
  ⟨h.1.symm, h.2.1.flip.imp fun _ _ e => ⟨e.1.symm, e.2.1.symm, e.2.2.symm⟩, h.2.2.1.symm,
    h.2.2.2.symm⟩

/-- A transitive relation of the elements is transitive on lists. -/
private theorem forall₂_trans {α : Type} {Q : α → α → Prop} (hQ : ∀ a b c, Q a b → Q b c → Q a c) :
    ∀ {l₁ l₂ l₃ : List α}, List.Forall₂ Q l₁ l₂ → List.Forall₂ Q l₂ l₃ → List.Forall₂ Q l₁ l₃
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h₁ r₁, .cons h₂ r₂ => .cons (hQ _ _ _ h₁ h₂) (forall₂_trans hQ r₁ r₂)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
private theorem SameAt.trans {T : C.Term} {a b c : ExecState C P} (h : SameAt T a b) (h' : SameAt T b c) :
    SameAt T a c :=
  ⟨h.1.trans h'.1, forall₂_trans (fun _ _ _ e e' => ⟨e.1.trans e'.1, e.2.1.trans e'.2.1,
    e.2.2.trans e'.2.2⟩) h.2.1 h'.2.1, h.2.2.1.trans h'.2.2.1, h.2.2.2.trans h'.2.2.2⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
/-- When each honest operator is live at a cut, the states before the check are the states of its
entries. -/
theorem states_eq_of_live {σ ρ : Type} (st : ρ → ExecState C P) (c₀ : Cut C P (World hs C) σ)
    (x : (σ × (C.Party → Option ρ)) × World hs C) (corrupt₀ : ∀ i ∈ R.D.1, c₀.1.2 i = none)
    (state : ∀ i e, x.1.2 i = some e → c₀.1.2 i = some (st e))
    (all : ∀ i, i ∉ R.D.1 → (x.1.2 i).isSome) : c₀.1.2 = fun i => (x.1.2 i).map st := by
  funext i
  by_cases hi : i ∈ R.D.1
  · rw [corrupt₀ i hi]
    cases hx : x.1.2 i with
    | none => rfl
    | some e =>
      have h := state i e hx
      rw [corrupt₀ i hi] at h
      cases h
  · obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (all i hi)
    rw [state i e he, he]
    rfl

omit [Field E] [Algebra Bit E] in
/-- With related cuts, no split in the real run gives no split in the emulated run. -/
theorem noSplit_right (real : Hash C (OracleComp (unifSpec + hs))) {pre : Program P} {s : Sym}
    {cL cR : Cut C P (World hs C) σ} (rel : Related real R pre s cL cR) (h : NoSplit cL.1.2) :
    NoSplit cR.1.2 := by
  intro i j a b ha hb T hi hj
  by_cases hT : KnownTo R.D.1 T
  · have li := rel.live i
    have lj := rel.live j
    rw [ha] at li
    rw [hb] at lj
    obtain ⟨a', ha'⟩ := Option.isSome_iff_exists.1 li
    obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.1 lj
    exact ((rel.known i a' a ha' ha T hT).symm.trans (h i j a' b' ha' hb' T hi hj)).trans
      (rel.known j b' b hb' hb T hT)
  · exact rel.lackedR i j a b ha hb T hT hi hj

/-- The bad event of the first coin in a run with the cut `c₀` before the check. Each honest
operator is live, no copy splits, an additive error at a bit inside the counts `counts` is nonzero,
and the common coin makes the claim of the first slice right. -/
def firstBadEvent (N : ℕ) (counts : List ℕ) (c₀ : Cut C P (World hs C) σ)
    (b : (σ × (C.Party → Option (SliceEntry C P E))) × World hs C) : Prop :=
  (∀ i, i ∉ R.D.1 → (b.1.2 i).isSome) ∧ AllLive R.D c₀.1.2 ∧ NoSplit c₀.1.2 ∧
    (∃ k g, k < counts.length ∧ g < counts.getD k 0 ∧ deviation R.D c₀.1.2 k g ≠ 0) ∧
    ∃ τ : List E, (∀ i e, b.1.2 i = some e → e.2.1 = τ) ∧ firstBad K R N c₀.1.2 τ

/-- Bit `k` of the flat list of the bits of each element of a list is bit `g` of element `m`, with
`flatPos` of the lengths. -/
theorem getD_flatMap_vector_elements {α R : Type} [Zero R] (c : α → ℕ) (f : α → ℕ → R) :
    ∀ (l : List α) (k : ℕ), (l.flatMap fun a => vector (c a) (f a)).getD k 0 =
      match flatPos (l.map c) k with
      | some (m, g) => (l[m]?.map fun a => f a g).getD 0
      | none => 0
  | [], k => by simp [flatPos]
  | a :: l, k => by
    simp only [List.flatMap_cons, List.map_cons, flatPos]
    by_cases hk : k < c a
    · rw [ite_eq_left hk, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by simpa [vector] using hk)]
      simp [vector, hk]
    · rw [ite_eq_right hk, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by simp [vector]; omega)]
      simp only [vector, List.length_map, List.length_range]
      have ih := getD_flatMap_vector_elements c f l (k - c a)
      simp only [vector] at ih
      rw [← List.getD_eq_getElem?_getD, ih]
      cases flatPos (l.map c) (k - c a) <;> simp

/-- The flat bits of part `part` of the tuples of the first honest holder of each term, with the
counts `counts`. -/
def flatShare (D : Coalition C) (st : C.Party → Option (ExecState C P)) (counts : List ℕ)
    (part : Tuple C → Shares C Bit) : Shares C Bit := fun T k =>
  match flatPos counts k with
  | some (m, g) => ((((supplier D T).bind st).bind (·.tuples[m]?)).map (part · T g)).getD 0
  | none => 0

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
/-- An honest holder of a term with a state has a first honest holder with a state of the same
copy, when each honest operator is live and no copy splits. -/
private theorem supplier_same (D : Coalition C) (st : C.Party → Option (ExecState C P))
    (live : AllLive D st) (split : NoSplit st) (i : C.Party) (a : ExecState C P)
    (ha : st i = some a) (hi : i ∉ D.1) (T : C.Term) (hT : i ∈ C.holders T) :
    ∃ b, (supplier D T).bind st = some b ∧ SameAt T a b := by
  obtain ⟨j, hj⟩ : ∃ j, supplier D T = some j := by
    refine Option.ne_none_iff_exists'.1 fun h => ?_
    have := List.find?_eq_none.1 h i (by simp [Committee.parties])
    simp [hi, hT] at this
  have hp := List.find?_some hj
  simp only [decide_eq_true_eq] at hp
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (live j hp.1)
  exact ⟨b, by rw [hj, Option.bind_some, hb], split i j a b ha hb T hT hp.2⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The lifted part of an honest holder is the flat share, when each honest operator is live, no
copy splits and each state has the counts `counts`. -/
theorem liftedPart_flatShare (D : Coalition C) (st : C.Party → Option (ExecState C P))
    (counts : List ℕ) (live : AllLive D st) (split : NoSplit st)
    (hcounts : ∀ i a, st i = some a → a.tuples.map (·.count) = counts)
    (part : Tuple C → Shares C Bit)
    (hpart : ∀ T (τ τ' : Tuple C), τ.x T = τ'.x T ∧ τ.y T = τ'.y T ∧ τ.z T = τ'.z T →
      part τ T = part τ' T)
    (i : C.Party) (a : ExecState C P) (ha : st i = some a) (hi : i ∉ D.1) (T : C.Term)
    (hT : i ∈ C.holders T) :
    liftedPart (E := E) a.tuples part T = fun k => algebraMap Bit E (flatShare D st counts part T k) := by
  obtain ⟨b, hb, same⟩ := supplier_same D st live split i a ha hi T hT
  funext k
  unfold liftedPart flatShare
  rw [getD_flatMap_vector_elements (fun τ : Tuple C => τ.count)
    (fun τ g => algebraMap Bit E (part τ T g)) a.tuples k, hcounts i a ha, hb]
  simp only [Option.bind_some]
  cases hk : flatPos counts k with
  | none => simp
  | some p =>
    obtain ⟨m, g⟩ := p
    dsimp only
    have rel := same.2.1
    rcases ha' : a.tuples[m]? with _ | τ
    · have : b.tuples[m]? = none := by
        rw [List.getElem?_eq_none_iff] at ha' ⊢
        rw [← rel.length_eq]
        exact ha'
      simp [this]
    · obtain ⟨τ', hτ', hrel⟩ : ∃ τ', b.tuples[m]? = some τ' ∧
          (τ.x T = τ'.x T ∧ τ.y T = τ'.y T ∧ τ.z T = τ'.z T) := by
        have hm : m < a.tuples.length := (List.getElem?_eq_some_iff.1 ha').1
        refine ⟨b.tuples[m]'(rel.length_eq ▸ hm), List.getElem?_eq_getElem _, ?_⟩
        have := List.forall₂_iff_get.1 rel |>.2 m hm (rel.length_eq ▸ hm)
        rw [List.getElem?_eq_some_iff] at ha'
        obtain ⟨_, rfl⟩ := ha'
        exact this
      simp [hτ', hpart T τ τ' hrel]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
/-- At a position of tuple `m` and bit `g`, the value of the flat share is the value of part
`part` of tuple `m` at the first honest holders. -/
theorem sum_flatShare (D : Coalition C) (st : C.Party → Option (ExecState C P)) (counts : List ℕ)
    (part : Tuple C → Shares C Bit) (k m g : ℕ) (hk : flatPos counts k = some (m, g)) :
    ∑ T, flatShare D st counts part T k =
      total D st (fun a T => ((a.tuples[m]?).map (part · T g)).getD 0) := by
  unfold flatShare total
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [hk]
  dsimp only
  cases (supplier D T).bind st with
  | none => rfl
  | some a => cases a.tuples[m]? <;> rfl

/-- With related cuts where each honest operator is live and no copy splits, the error of the
first claim is the same in the two runs. The claim minus its target is one polynomial of the coins
in the additive errors (Goyal and Song, Lemma 4), and the additive errors are equal. -/
private theorem firstError_same (real : Hash C (OracleComp (unifSpec + hs))) {pre : Program P} {s : Sym}
    {cL cR : Cut C P (World hs C) σ} (rel : Related real R pre s cL cR) (N : ℕ) (hN : N ≠ 0)
    (τ : List E) (hl : AllLive R.D cL.1.2) (hn : NoSplit cL.1.2) :
    firstError K R N cL.1.2 τ = firstError K R N cR.1.2 τ := by
  have hlR : AllLive R.D cR.1.2 := fun i hi => by
    rw [← rel.live i]
    exact hl i hi
  have hnR := noSplit_right R real rel hn
  have countsL : ∀ i a, cL.1.2 i = some a → a.tuples.map (·.count) = s.tupleCounts :=
    fun i a ha => (rel.scheduleL i a ha).2.2.2.2.1
  have countsR : ∀ i a, cR.1.2 i = some a → a.tuples.map (·.count) = s.tupleCounts :=
    fun i a ha => (rel.scheduleR i a ha).2.2.2.2.1
  have held : ∀ (st : C.Party → Option (ExecState C P)), AllLive R.D st → NoSplit st →
      (∀ i a, st i = some a → a.tuples.map (·.count) = s.tupleCounts) →
      ∀ (part : Tuple C → Shares C Bit),
      (∀ T (τ τ' : Tuple C), τ.x T = τ'.x T ∧ τ.y T = τ'.y T ∧ τ.z T = τ'.z T →
        part τ T = part τ' T) →
      ∀ i, i ∉ R.D.1 → ∀ T, i ∈ C.holders T →
        ((st i).map fun a => liftedPart (E := E) a.tuples part).getD 0 T =
          fun k => algebraMap Bit E (flatShare R.D st s.tupleCounts part T k) := by
    intro st live split counts part hpart i hi T hT
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (live i hi)
    rw [ha, Option.map_some, Option.getD_some]
    exact liftedPart_flatShare R.D st s.tupleCounts live split counts part hpart i a ha hi T hT
  have identity := fun (st : C.Party → Option (ExecState C P)) (live : AllLive R.D st)
      (split : NoSplit st) (counts : ∀ i a, st i = some a → a.tuples.map (·.count) = s.tupleCounts) =>
    sound_initial_identity K R.D N hN (flatShare R.D st s.tupleCounts (·.x))
      (flatShare R.D st s.tupleCounts (·.y)) (flatShare R.D st s.tupleCounts (·.z))
      (fun i => ((st i).map fun a => liftedPart a.tuples (·.x)).getD 0)
      (fun i => ((st i).map fun a => liftedPart a.tuples (·.y)).getD 0)
      (fun i => ((st i).map fun a => liftedPart a.tuples (·.z)).getD 0)
      (held st live split counts _ fun _ _ _ h => h.1)
      (held st live split counts _ fun _ _ _ h => h.2.1)
      (held st live split counts _ fun _ _ _ h => h.2.2) τ
  have errors : ∀ (st : C.Party → Option (ExecState C P)) (k : ℕ),
      shareValue (flatShare R.D st s.tupleCounts (·.z)) k -
          shareValue (flatShare R.D st s.tupleCounts (·.x)) k *
            shareValue (flatShare R.D st s.tupleCounts (·.y)) k =
        match flatPos s.tupleCounts k with
        | some (m, g) => deviation R.D st m g
        | none => 0 := by
    intro st k
    cases hk : flatPos s.tupleCounts k with
    | none => simp [shareValue, flatShare, hk]
    | some p =>
      obtain ⟨m, g⟩ := p
      unfold shareValue
      rw [sum_flatShare R.D st _ _ k m g hk, sum_flatShare R.D st _ _ k m g hk,
        sum_flatShare R.D st _ _ k m g hk, CharTwo.sub_eq_add]
      rfl
  have same : (fun k => shareValue (flatShare R.D cL.1.2 s.tupleCounts (·.z)) k -
        shareValue (flatShare R.D cL.1.2 s.tupleCounts (·.x)) k *
          shareValue (flatShare R.D cL.1.2 s.tupleCounts (·.y)) k) =
      fun k => shareValue (flatShare R.D cR.1.2 s.tupleCounts (·.z)) k -
        shareValue (flatShare R.D cR.1.2 s.tupleCounts (·.x)) k *
          shareValue (flatShare R.D cR.1.2 s.tupleCounts (·.y)) k := by
    funext k
    rw [errors, errors]
    cases flatPos s.tupleCounts k with
    | none => rfl
    | some p => exact rel.deviations hl hn p.1 p.2
  have eL := identity cL.1.2 hl hn countsL
  have eR := identity cR.1.2 hlR hnR countsR
  rw [same] at eL
  exact eL.trans eR.symm

/-- At the start of the head, the runs have equal slice claim errors and honest holders have equal
vectors for each known term. -/
private theorem sliceErrEq_first (real : Hash C (OracleComp (unifSpec + hs))) {pre : Program P} {s : Sym}
    {cL cR : Cut C P (World hs C) σ} (rel : Related real R pre s cL cR) (N : ℕ) (hN : N ≠ 0)
    (xL xR : (σ × (C.Party → Option (SliceEntry C P E))) × World hs C)
    (stateL : ∀ i e, xL.1.2 i = some e → cL.1.2 i = some e.1)
    (stateR : ∀ i e, xR.1.2 i = some e → cR.1.2 i = some e.1)
    (initL : ∀ i e, xL.1.2 i = some e → e.2.2.1 = sliceInit K N e.1 e.2.1)
    (initR : ∀ i e, xR.1.2 i = some e → e.2.2.1 = sliceInit K N e.1 e.2.1)
    (live : ∀ i, (xL.1.2 i).isSome = (xR.1.2 i).isSome)
    (coins : ∀ i a b, xL.1.2 i = some a → xR.1.2 i = some b → a.2.1 = b.2.1)
    (coinL : (∀ i, i ∉ R.D.1 → (xL.1.2 i).isSome) →
      ∃ τ : List E, ∀ i e, xL.1.2 i = some e → e.2.1 = τ) :
    SliceErrEq K R N 0 cL xL xR := by
  intro all hn
  have allR : ∀ i, i ∉ R.D.1 → (xR.1.2 i).isSome := fun i hi => by rw [← live i]; exact all i hi
  have hl : AllLive R.D cL.1.2 := fun i hi => by
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (all i hi)
    rw [stateL i e he]
    rfl
  have selfL : ∀ i a, cL.1.2 i = some a → a.ctx.self = i := fun i a ha => by
    rw [(rel.scheduleL i a ha).1]
    rfl
  have selfR : ∀ i a, cR.1.2 i = some a → a.ctx.self = i := fun i a ha => by
    rw [(rel.scheduleR i a ha).1]
    rfl
  refine ⟨fun i i' a b ha hb T _ hi hi' => ?_, fun τ hτ => ?_⟩
  · obtain ⟨τ, hτ⟩ := coinL all
    rw [initL i a ha, initL i' b hb, hτ i a ha, hτ i' b hb]
    exact sliceInit_congr K N τ T a.1 b.1 (hn i i' a.1 b.1 (stateL i a ha) (stateL i' b hb) T hi hi')
      (by rw [(rel.scheduleL i a.1 (stateL i a ha)).2.2.2.2.1,
        (rel.scheduleL i' b.1 (stateL i' b hb)).2.2.2.2.1])
  · have hτR : ∀ i e, xR.1.2 i = some e → e.2.1 = τ := fun i e he => by
      have li := live i
      rw [he] at li
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 li
      rw [← coins i a e ha he]
      exact hτ i a ha
    rw [sliceErr_initial K R N cL xL stateL selfL initL all τ hτ,
      sliceErr_initial K R N cR xR stateR selfR initR allR τ hτR]
    exact firstError_same K R real rel N hN τ hl hn

/-- If every nonzero additive error lies within the tuple counts, the first coin's bad-event bound
in the emulated run gives the initial slice step. -/
private theorem sliceInv_first (real : Hash C (OracleComp (unifSpec + hs))) {pre : Program P} {s : Sym}
    (hst : s.stage = .rerandomized) (net₀ : NetAdversary hs C E) (N : ℕ) (hN : N ≠ 0)
    (counts : List ℕ)
    (cL cR : Cut C P (World hs C) net₀.State) (rel : Related real R pre s cL cR)
    (window : R.window (R.label pre)) (ε : ℝ≥0∞)
    (tails : ∀ k g, deviation R.D cR.1.2 k g ≠ 0 → k < counts.length ∧ g < counts.getD k 0)
    (hbad : Pr{let b ← (cutPhase R.D (liftNet net₀) 1 (firstCoinAt (hiddenHash real R.D) K N)
      cR)}[firstBadEvent K R N counts cR b] ≤ ε) :
    Transports ε (SliceInv real K R pre s N 0)
      (cutPhase R.D (liftNet net₀) 1 (firstCoinAt (hiddenHash real R.D) K N) cL)
      (cutPhase R.D (liftNet net₀) 1 (firstCoinAt (hiddenHash real R.D) K N) cR) := by
  have selfL : ∀ i a, cL.1.2 i = some a → a.ctx.self = i := fun i a ha => by
    rw [(rel.scheduleL i a ha).1]
    rfl
  have selfR : ∀ i a, cR.1.2 i = some a → a.ctx.self = i := fun i a ha => by
    rw [(rel.scheduleR i a ha).1]
    rfl
  refine sliceInv_first_of_after K R real net₀ N cL cR rel window ε (firstBadEvent K R N counts cR)
    hbad
    fun x y mid state' sent h' hle hb => sliceInv_first_after K R real hst N rel x y mid state' sent
      h' hle (firstState_coin K R real N cL.1.2 x.1 sent selfL)
      (firstState_coin K R real N cR.1.2 y.1 sent selfR) ?_
      (sliceErrEq_first K R real rel N hN _ _
        (fun i e h => (firstState_entry K R real N _ _ sent i e h).1)
        (fun i e h => (firstState_entry K R real N _ _ sent i e h).1)
        (fun i e h => (firstState_entry K R real N _ _ sent i e h).2.1)
        (fun i e h => (firstState_entry K R real N _ _ sent i e h).2.1)
        (fun i => (firstState_rel K R real rel N x y mid sent i).1)
        (fun i a b ha hb => (firstState_rel K R real rel N x y mid sent i).2 a b ha hb)
        (firstState_coin K R real N cL.1.2 x.1 sent selfL))
  exact sliceSound_first K R N cR _ (fun i e h => (firstState_entry K R real N _ _ sent i e h).1)
      selfR (fun i e h => (firstState_entry K R real N _ _ sent i e h).2.1)
      fun all hl hn ⟨k, g, hd⟩ τ hτ hfb =>
        hb ⟨all, hl, hn, ⟨k, g, (tails k g hd).1, (tails k g hd).2, hd⟩, τ, hτ, hfb⟩

/-- The bound of the bad event of the first coin in the emulated run, with the error of
`CheckSteps`. -/
def FirstBound (real : Hash C (OracleComp (unifSpec + hs))) (P : Type) [Fintype E] : Prop :=
  ∀ R : Run C P, R.Proper → ∀ (s : Sym) (pre : Program P),
    pre ++ [.check] <+: R.program → pre.symFrom Sym.start = some s →
    s.stage = .rerandomized → ∀ (net₀ : NetAdversary hs C E) (cL cR : Cut C P (World hs C) net₀.State),
      Related real R pre s cL cR →
        Pr{let b ← (cutPhase R.D (liftNet net₀) 1 (firstCoinAt (hiddenHash real R.D) K s.tupleBits)
          cR)}[firstBadEvent K R s.tupleBits s.tupleCounts cR b] ≤
          ENNReal.ofReal ((coins s.tupleBits : ℝ) / (Fintype.card E - 2))

/-- The bound on the first coin and localization of nonzero errors in the emulated run give the
first phase of `CheckSteps`. -/
theorem checkFirst_of_bound [Fintype E] (real : Hash C (OracleComp (unifSpec + hs)))
    (bound : FirstBound K real P) (R : Run C P) (proper : R.Proper) (s : Sym) (pre : Program P)
    (path : pre ++ [.check] <+: R.program) (hsym : pre.symFrom Sym.start = some s)
    (hst : s.stage = .rerandomized) (net₀ : NetAdversary hs C E)
    (cL cR : Cut C P (World hs C) net₀.State) (rel : Related real R pre s cL cR)
    (tails : ∀ k g, deviation R.D cR.1.2 k g ≠ 0 →
      k < s.tupleCounts.length ∧ g < s.tupleCounts.getD k 0) :
    Transports (ENNReal.ofReal ((coins s.tupleBits : ℝ) / (Fintype.card E - 2)))
      (SliceInv real K R pre s s.tupleBits 0)
      (cutPhase R.D (liftNet net₀) 1 (firstCoinAt (hiddenHash real R.D) K s.tupleBits) cL)
      (cutPhase R.D (liftNet net₀) 1 (firstCoinAt (hiddenHash real R.D) K s.tupleBits) cR) :=
  sliceInv_first K R real hst net₀ s.tupleBits (check_counts R proper pre s path hsym hst).1
    s.tupleCounts cL cR rel
    (R.window_of_path proper hsym path) _ tails (bound R proper s pre path hsym hst net₀ cL cR rel)

end First

end ThresholdLeanXmss.Mpc
