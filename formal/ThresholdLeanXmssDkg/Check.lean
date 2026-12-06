module

public import ThresholdLeanXmssDkg.BuildingBlocks

/-!
# The DKG: the check

The check of GS20, Section 5, with compression parameter `k = 2`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} {κ : Type} {G : OracleSpec κ}

def sliceOf (count k : ℕ) : ℕ := k / sliceWidth count

def wordOf (count k : ℕ) : ℕ := k / 2 ^ wordBits % sliceLength count

def bitOf (k : ℕ) : Fin (2 ^ wordBits) := ⟨k % 2 ^ wordBits, Nat.mod_lt _ (by positivity)⟩

/-- The building blocks that the check calls, namely the values of `F_coin`, the inner products of
`F_extendMult` as a replicated sharing, and the PRSS outputs of `F_rand`. -/
structure CheckBuildingBlocks (hs : OracleSpec ι) (C : Committee) (E : Type) {κ : Type}
    (G : OracleSpec κ) where
  coin : ℕ → RunM hs C E G (List E)
  extendMult : List (Product C E) → RunM hs C E G (Shares C E)
  randElements : ℕ → RunM hs C E G (PrssOutput C E)
  randBits : ℕ → RunM hs C E G (PrssOutput C Bit)

section Check

variable (hash : Hash C (OracleComp (unifSpec + hs))) [Field E] [Algebra Bit E] (K : Constants C E)
  (ctx : Context C) (buildingBlocks : CheckBuildingBlocks hs C E G)

/-- An element of `E` from the first 128 bits of a hash output. -/
def elementOfHash (h : Seed) : E := K.encode.symm fun b => (bitsOfDigest (halfOf 0 h)).getD b.val 0

/-- The key of a coin, `H` of the tag of the batch, the label `ρ` of its `Rand(ρ, 1)` and its two
opened values, which are two calls of `Coin` of GS20, Protocol 6, in one round. -/
def coinKey : RunM hs C E G Seed := do
  let state ← get
  let values ← buildingBlocks.coin 2
  StateT.lift (localStep (hash.coinKey state.tag state.label
    (values.flatMap fun v => List.ofFn (K.encode v))))

/-- `count` expanded values of a coin key. -/
def expand (key : Seed) (count : ℕ) : RunM hs C E G (List E) :=
  StateT.lift (localStep ((List.range count).mapM fun k => elementOfHash K <$> hash.expand key k))

/-- The first expanded value outside `{0, 1}` from position `index`, within `tries` positions. -/
def findChallenge (key : Seed) : ℕ → ℕ → OracleComp (unifSpec + hs) (Option E)
  | 0, _ => pure none
  | tries + 1, index => do
      let r := elementOfHash K (← hash.expand key index)
      match Classical.propDecidable (r ≠ 0 ∧ r ≠ 1) with
      | isTrue _ => pure (some r)
      | isFalse _ => findChallenge key tries (index + 1)

/-- A challenge, the first expanded value of a fresh coin outside `{0, 1}`. -/
def challenge : RunM hs C E G E := do
  let key ← coinKey hash K buildingBlocks
  let some r ← StateT.lift (localStep (findChallenge hash K key challengeTries
      0)) | StateT.lift failure
  pure r

/-- The check of the tuples (GS20, Protocols 13 to 15).
A check of no tuple accepts at once. -/
def check (tuples : List (Tuple C)) : RunM hs C E G Unit := do
  let lift := fun (part : Tuple C → Shares C Bit) (T : C.Term) =>
    tuples.flatMap fun τ => vector τ.count fun g => algebraMap Bit E (part τ T g)
  let X : Shares C E := fun T k => (lift (·.x) T).getD k 0
  let Y : Shares C E := fun T k => (lift (·.y) T).getD k 0
  let Z : Shares C E := fun T k => (lift (·.z) T).getD k 0
  let count := (tuples.map (·.count)).sum
  if count = 0 then return
  let m := halvings count
  let d := coins count
  let s := sliceBits
  let width := sliceWidth count
  -- De-linearization with the coins `τ` and the word weights `x^q`. The claim weighs tuple `k` by
  -- `τ^h τ^w x^q`, and `x` keeps `τ^w x^q`.
  let τ ← expand hash K (← coinKey hash K buildingBlocks) d
  StateT.lift (require (∀ b < s, τ.getD b 0 ≠ 0))
  let wordWeight := fun k => coinProduct τ s (d - s) (wordOf count k) * K.weight (bitOf k)
  let claim : Shares C E := fun T _ => ∑ k ∈ Finset.range (2 ^ s * width),
    coinProduct τ 0 s (sliceOf count k) * wordWeight k * Z T k
  -- The slice steps fold the top bit of the slice with the coin `c_j` kept out of `x`.
  let (xs, ys, D) ← (List.range s).foldlM (init := ((fun T k => wordWeight k * X T k : Shares C E),
      Y,
      conv K ctx claim 0)) fun (xs, ys, D) j => do
    let half := width * 2 ^ (s - 1 - j)
    let rest := fun k => coinProduct τ 0 (s - 1 - j) (k / width)
    let t ← buildingBlocks.extendMult [.replicated (fun T k => rest k * xs T k) ys half,
      .replicated (fun T k => rest k * (xs T k + xs T (k + half))) (fun T k => ys T k + ys T
          (k + half)) half]
    let r ← challenge hash K buildingBlocks
    let t₀ := conv K ctx t 0
    let tInf := conv K ctx t 1
    let t₁ := (D + t₀) / τ.getD (s - 1 - j) 0
    let fold := fun (v : Shares C E) T k => v T k + r * (v T k + v T (k + half))
    pure (fold xs, fold ys, (1 + r) * t₀ + r * t₁ + r * (1 + r) * tInf)
  -- Dimension-Reduction with `k = 2` (GS20, Protocol 14).
  let (A, B, D) ← (List.range (m - s)).foldlM (init := (conv K ctx xs, conv K ctx ys, D))
    fun (A, B, D) j => do
      let length := halvedLength^[j] width
      let half := halvedLength length
      let hi := fun (v : ℕ → E) k => if k + half < length then v (k + half) else 0
      let sum := fun (v : ℕ → E) k => v k + hi v k
      let p ← buildingBlocks.extendMult [.shamir A B half, .shamir (sum A) (sum B) half]
      let r ← challenge hash K buildingBlocks
      let fold := fun (v : ℕ → E) k => v k + r * (v k + hi v k)
      pure (fold A, fold B, conv K ctx p 0 + (D + conv K ctx p 1) * r + conv K ctx p 1 * r ^ 2)
  -- Randomization (GS20, Protocol 15), with the digests before its coin.
  let w ← buildingBlocks.randElements 2
  let wa := conv K ctx w.1 0
  let wb := conv K ctx w.1 1
  let q ← buildingBlocks.extendMult [.shamir (fun _ => wa) (fun _ => wb) 1,
    .shamir (fun _ => wa + A 0) (fun _ => wb + B 0) 1]
  let q₀ := conv K ctx q 0
  let q₂ := conv K ctx q 1
  let salts ← buildingBlocks.randBits 256
  compareDigests hash ctx salts.1
  let r ← challenge hash K buildingBlocks
  let opened ← StateT.lift (openSh K ctx (fun k => match k with
    | 0 => wa + r * (wa + A 0)
    | 1 => wb + r * (wb + B 0)
    | _ => q₀ + (D + q₀ + q₂) * r + q₂ * r ^ 2) 3)
  StateT.lift (require (opened 0 * opened 1 = opened 2))

/-- The building blocks of the real check, from the PRSS keys of the ceremony. -/
def realCheckBuildingBlocks : CheckBuildingBlocks hs C E G where
  coin count := do coinWith K ctx (← prssRandomness ctx (elementCodec hash K) 1 count) count
  extendMult products := do
    let randomness ← prssRandomness ctx (elementCodec hash K) 0 products.length
    reshare K ctx (elementCodec hash K) randomness
      (fun g => match products[g]?
          with | some p => productShare K ctx p | none => 0) products.length
  randElements count := prssRandomness ctx (elementCodec hash K) 1 count
  randBits count := prssRandomness ctx (bitCodec hash) 2 count

end Check

end ThresholdLeanXmss.Dkg
