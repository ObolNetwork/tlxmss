module

public import ThresholdLeanXmssDkg.Network
public import ThresholdLeanXmssDkg.Operator

/-!
# The DKG: the building blocks of the MPC

The share algebra, the PRSS randomness, the reshares, `OpenRep`, `OpenSh`, `Coin` and the comparison
of the salted digests, as programs of one operator.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} {κ : Type} {G : OracleSpec κ}

/-! ## The share algebra -/

/-- A replicated sharing of a vector at one operator, meaningful at its held terms (CDI05). -/
abbrev Shares (C : Committee) (R : Type) := C.Term → ℕ → R

/-- An inner product that the check reshares. -/
inductive Product (C : Committee) (E : Type)
  /-- Of two replicated vectors, which `MulRep` shares in the slice steps. -/
  | replicated (x y : Shares C E) (count : ℕ)
  /-- Of two Shamir vectors, which `MulSh` shares. -/
  | shamir (x y : ℕ → E) (count : ℕ)

section Sharing

variable [Field E] [Algebra Bit E] (K : Constants C E) (ctx : Context C)

/-- `MulRep`, the additive share of the products of two replicated sharings. -/
def mulRep {R : Type} [CommRing R] (x y : Shares C R) : ℕ → R := fun g =>
  ∑ AB ∈ K.pairs ctx.self, x AB.1 g * y AB.2 g

/-- `ψ_T(α_i)`, the weight of term `T` at operator `i` in `Conv`. -/
def psi (T : C.Term) (i : C.Party) : E :=
  ∏ j ∈ T.1, (K.point i + K.point j) / K.point j

/-- `Conv`, the Shamir share of a replicated sharing over `E`. -/
def conv (x : Shares C E) : ℕ → E := fun g =>
  ∑ T ∈ Finset.univ.filter (ctx.self ∈ C.holders ·), psi K T ctx.self * x T g

/-- `λ_i`, the Lagrange weight of `α_i` at `0` among all `n` points. -/
def lagrangeAll (i : C.Party) : E :=
  ∏ j ∈ Finset.univ.erase i, K.point j / (K.point j + K.point i)

/-- `MulSh`, the additive share of the inner product of two Shamir vectors of length `count`. -/
def mulSh (x y : ℕ → E) (count : ℕ) : E :=
  lagrangeAll K ctx.self * ∑ g ∈ Finset.range count, x g * y g

/-- The additive share of an inner product. -/
def productShare : Product C E → E
  | .replicated x y count => ∑ g ∈ Finset.range count, mulRep K ctx x y g
  | .shamir x y count => mulSh K ctx x y count

/-- The Lagrange weight of the point of operator `l` at `x`, among the first `t` operators. -/
def lagrangeFirst (x : E) (l : C.Party) : E :=
  ∏ k ∈ (Finset.univ.filter fun k : C.Party => k.val < C.t).erase l,
    (x - K.point k) / (K.point l - K.point k)

/-- `τ^a`, the product of the coins `τ[offset + b]` at the set bits `b < width` of `a`. -/
def coinProduct (τ : List E) (offset width a : ℕ) : E :=
  ∏ b ∈ Finset.range width, if a.testBit b then τ.getD (offset + b) 0 else 1

end Sharing

/-! ## The building blocks -/

/-- The state of a run, namely the running value `h_T` of each term, the next round label, and the
tag of the batch. -/
structure RunState (C : Committee) where
  history : C.Term → List Bit
  label : ℕ
  tag : ℕ

/-- A program of one run. -/
abbrev RunM (hs : OracleSpec ι) (C : Committee) (E : Type) {κ : Type} (G : OracleSpec κ) :=
  StateT (RunState C) (PartyM hs C E G)

def vector {R : Type} (count : ℕ) (v : ℕ → R) : List R := (List.range count).map v

/-- The digest of 128 bits, least significant first, the inverse of `bitsOfDigest`. -/
def digestOfBits (bits : List Bit) : Digest :=
  ⟨UInt64.ofNat (∑ k ∈ Finset.range 64, (bits.getD k 0).val * 2 ^ k),
    UInt64.ofNat (∑ k ∈ Finset.range 64, (bits.getD (64 + k) 0).val * 2 ^ k)⟩

/-- How the values of a sharing travel and how a stream gives them, as bits of the circuit or as
elements of the check. -/
structure Codec (hs : OracleSpec ι) (C : Committee) (E R : Type) where
  pack : List R → Msg E
  unpack : Option (Msg E) → ℕ → R
  draw : KeyName C → Seed → ℕ → ℕ → ℕ → OracleComp (unifSpec + hs) (ℕ → R)
  toBits : R → List Bit

/-- The PRSS outputs of one round, namely the terms `r_T` of `Rand` and the pair streams `Z_ij`. -/
abbrev PrssOutput (C : Committee) (R : Type) := Shares C R × (C.Party → ℕ → R)

section BuildingBlocks

variable (hash : Hash C (OracleComp (unifSpec + hs))) [Field E] [Algebra Bit E] (K : Constants C E)
  (ctx : Context C)

/-- `count` bits of `PRG(key, ρ, idx)`. -/
def prgBits (name : KeyName C) (key : Seed) (ρ idx count : ℕ) : OracleComp (unifSpec + hs)
    (ℕ → Bit) := do
  let bits ← (List.range count).mapM fun position => hash.stream name key ρ idx position
  pure fun g => bits.getD g 0

def bitCodec : Codec hs C E Bit where
  pack := .bits
  unpack := Msg.bitAt
  draw := prgBits hash
  toBits b := [b]

def elementCodec : Codec hs C E E where
  pack := .elements
  unpack := Msg.elementAt
  draw name key ρ idx count := do
    let bits ← prgBits hash name key ρ idx (elementBits * count)
    pure fun g => K.encode.symm fun b => bits (elementBits * g + b)
  toBits x := List.ofFn (K.encode x)

/-- A fresh round label. -/
def freshLabel : RunM hs C E G ℕ := modifyGet fun s => (s.label, { s with label := s.label + 1 })

/-- `Rand(ρ, idx)` and the pair streams of round `ρ`, from the PRSS keys (CDI05). -/
def prssRandomness {R : Type} [Zero R] (codec : Codec hs C E R) (idx count : ℕ) :
    RunM hs C E G (PrssOutput C R) := do
  let ρ ← freshLabel
  let r ← StateT.lift (localStep (C.terms.mapM fun T =>
    if ctx.self ∈ C.holders T then codec.draw (.term T) (ctx.prss.term T) ρ idx count else pure fun
        _ => 0))
  let Z ← StateT.lift (localStep (C.parties.mapM fun j =>
    if h : j = ctx.self then pure fun _ => 0
    else codec.draw (.pair (C.pairOf ctx.self j (Ne.symm h))) (ctx.prss.pair j) ρ idx count))
  pure (fun T => r.getD (C.terms.idxOf T) fun _ => 0, fun j => Z.getD j.val fun _ => 0)

/-- The filled terms `C` of a peer reshare. -/
def filledTerms : Finset C.Term := Finset.univ.map K.filled

/-- The operator that fills term `T` at position `g` of a reshare.
In peer mode operator `i` fills `T_i`.
In collector mode the collector `κ` of gate `g` fills `T*`. -/
def filler : ReshareMode → C.Term → ℕ → Option C.Party
  | .peer, T, _ => C.parties.find? (K.filled · = T)
  | .collector, T, g => if (K.collector g).1 = T then some (K.collector g).2 else none

/-- Each holder of a term appends the values that a reshare fills in it to `h_T` (`doc/dkg.md`
1.6). -/
def record {R : Type} (codec : Codec hs C E R) (mode : ReshareMode) (z : Shares C R) (count : ℕ) :
    RunM hs C E G Unit :=
  modify fun s => ⟨fun T => if ctx.self ∈ C.holders T then
    s.history T ++ ((List.range count).filter fun g => (filler K mode T g).isSome).flatMap
      (codec.toBits ∘ z T) else s.history T, s.label, s.tag⟩

/-- `Reshare` of an additive sharing in one round, with the PRSS outputs `randomness`.
Operator `i` sends `u_i` to the other holders of `T_i`, and each holder of a filled term records
it in `h_T`. -/
def reshare {R : Type} [Field R] (codec : Codec hs C E R) (randomness : PrssOutput C R) (v : ℕ → R)
    (count : ℕ) : RunM hs C E G (Shares C R) := do
  let i := ctx.self
  let (r, Z) := randomness
  let u : ℕ → R := fun g => v g + ∑ j ∈ Finset.univ.erase i, Z j g +
    ∑ T ∈ Finset.univ.filter (fun T => T ∉ filledTerms K ∧ K.owner T = i), r T g
  let inbox ← StateT.lift (exchange fun j =>
    if j ≠ i ∧ j ∈ C.holders (K.filled i) then some (codec.pack (vector count u)) else none)
  let z : Shares C R := fun T g =>
    if i ∉ C.holders T ∨ count ≤ g then 0
    else if T ∈ filledTerms K then
      ∑ j ∈ Finset.univ.filter (K.filled · = T), if j = i then u g else codec.unpack (inbox j) g
    else r T g
  record K ctx codec .peer z count
  pure z

/-- `Reshare` with the messages `extra` in the same frame. Operator `i` sends to each operator `j`
one frame with `extra j` and, for the other holders of `T_i`, `u_i`. It returns the new sharing
and the parts `extra` that it receives. -/
def reshareExtra {R : Type} [Field R] (codec : Codec hs C E R) (randomness : PrssOutput C R)
    (v : ℕ → R) (count : ℕ) (extra : Mail C E) : RunM hs C E G (Shares C R × Mail C E) := do
  let i := ctx.self
  let (r, Z) := randomness
  let u : ℕ → R := fun g => v g + ∑ j ∈ Finset.univ.erase i, Z j g +
    ∑ T ∈ Finset.univ.filter (fun T => T ∉ filledTerms K ∧ K.owner T = i), r T g
  let inbox ← StateT.lift (exchange fun j => (extra j).map fun m => .bundle (m ::
    if j ≠ i ∧ j ∈ C.holders (K.filled i) then [codec.pack (vector count u)] else []))
  let z : Shares C R := fun T g =>
    if i ∉ C.holders T ∨ count ≤ g then 0
    else if T ∈ filledTerms K then
      ∑ j ∈ Finset.univ.filter (K.filled · = T), if j = i then u g
        else codec.unpack (Msg.part (inbox j) 1) g
    else r T g
  record K ctx codec .peer z count
  pure (z, fun j => Msg.part (inbox j) 0)

/-- `Reshare` of the AND gates in collector mode, in two rounds.
Operator `i` sends `u_i` of gate `g` to the collector `κ` of `T*`, and `κ` sends the sum to the
other holders of `T*`. -/
def reshareCollector (randomness : PrssOutput C Bit) (v : ℕ → Bit) (count : ℕ) :
    RunM hs C E G (Shares C Bit) := do
  let i := ctx.self
  let (r, Z) := randomness
  let star := fun g => (K.collector g).1
  let kappa := fun g => (K.collector g).2
  let collectedBy := fun j => (List.range count).filter (kappa · = j)
  let u : ℕ → Bit := fun g => v g + ∑ j ∈ Finset.univ.erase i, Z j g +
    ∑ T ∈ Finset.univ.filter (fun T => T ≠ star g ∧ K.owner T = i), r T g
  let inbox ← StateT.lift (exchange fun j =>
    if j ≠ i then some (.bits ((collectedBy j).map u)) else none)
  let sum : ℕ → Bit := fun g => u g + ∑ j ∈ Finset.univ.erase i,
    Msg.bitAt (inbox j) ((collectedBy i).idxOf g)
  let forwardedTo := fun (κ h : C.Party) => (collectedBy κ).filter fun g => h ∈ C.holders (star g)
  let forward ← StateT.lift (exchange fun h =>
    if h ≠ i then some (.bits ((forwardedTo i h).map sum)) else none)
  let z : Shares C Bit := fun T g =>
    if i ∉ C.holders T ∨ count ≤ g then 0
    else if T = star g then
      if kappa g = i then sum g else Msg.bitAt (forward (kappa g)) ((forwardedTo
          (kappa g) i).idxOf g)
    else r T g
  record K ctx (bitCodec hash) .collector z count
  pure z

/-- `Reshare` of the AND gates in a mode. -/
def reshareWith (mode : ReshareMode) (randomness : PrssOutput C Bit) (v : ℕ → Bit) (count : ℕ) :
    RunM hs C E G (Shares C Bit) :=
  match mode with
  | .peer => reshare K ctx (bitCodec hash) randomness v count
  | .collector => reshareCollector hash K ctx randomness v count

/-- The additive share `Σ_{owner(T) = i} v_T` of a replicated sharing, which `Rerand` reshares. -/
def ownerSum {R : Type} [AddCommMonoid R] (v : Shares C R) : ℕ → R := fun g =>
  ∑ T ∈ Finset.univ.filter (K.owner · = ctx.self), v T g

/-- `[[1]]`, the public constant `1` in the term `publicTerm`. -/
def one {R : Type} [Zero R] [One R] : Shares C R := fun T _ => if T = K.publicTerm then 1 else 0

/-- `OpenRep` of a replicated bit vector.
For each term, the owner sends its copy and every other holder sends the hash of its copy to
each operator that lacks the term (MPClan, App. B). -/
def openRep (v : Shares C Bit) (count : ℕ) : PartyM hs C E G (ℕ → Bit) := do
  let i := ctx.self
  let digests ← localStep (C.terms.mapM fun T => hash.copy (vector count (v T)))
  let inbox ← exchange fun j => if j = i then none else some (.bundle [
    .bits ((C.terms.filter fun T => j ∉ C.holders T ∧ K.owner T = i).flatMap fun T => vector count
        (v T)),
    .hashes ((C.terms.zip digests).filterMap fun (T, d) =>
      if j ∉ C.holders T ∧ i ∈ C.holders T ∧ K.owner T ≠ i then some d else none)])
  let copies := fun j => Msg.part (inbox j) 0
  let hashes := fun j => Msg.part (inbox j) 1
  let copy : Shares C Bit := fun T g =>
    if i ∈ C.holders T then v T g else
      let owned := C.terms.filter fun T' => i ∉ C.holders T' ∧ K.owner T' = K.owner T
      Msg.bitAt (copies (K.owner T)) (count * owned.idxOf T + g)
  let copyDigests ← localStep (C.terms.mapM fun T => hash.copy (vector count (copy T)))
  require (∀ T : C.Term, i ∉ C.holders T → ∀ h ∈ C.holders T, h ≠ K.owner T →
    let sent := C.terms.filter fun T' => i ∉ C.holders T' ∧ h ∈ C.holders T' ∧ K.owner T' ≠ h
    (Msg.hashesOf (hashes h))[sent.idxOf T]? = (C.terms.zip copyDigests).lookup T)
  pure fun g => ∑ T, copy T g

/-- `OpenSh` of a Shamir vector.
Each operator interpolates the shares of the first `t` operators and aborts unless all `n`
shares lie on that polynomial. -/
def openSh (v : ℕ → E) (count : ℕ) : PartyM hs C E G (ℕ → E) := do
  let i := ctx.self
  let inbox ← exchange fun j => if j = i then none else some (.elements (vector count v))
  let share : C.Party → ℕ → E := fun j g => if j = i then v g else Msg.elementAt (inbox j) g
  let first := Finset.univ.filter fun l : C.Party => l.val < C.t
  require (∀ j : C.Party, ∀ g < count,
    share j g = ∑ l ∈ first, lagrangeFirst K (K.point j) l * share l g)
  pure fun g => ∑ l ∈ first, lagrangeFirst K 0 l * share l g

/-- `Coin`, `count` public values `OpenSh(Conv(Rand))` (GS20, Protocol 6). -/
def coinWith (randomness : PrssOutput C E) (count : ℕ) : RunM hs C E G (List E) := do
  let opened ← StateT.lift (openSh K ctx (conv K ctx randomness.1) count)
  pure (vector count opened)

/-- The salted digests `d_T` of the held terms go to every operator.
Each operator aborts unless all holders of each term sent the same digest (CGH+18, Protocol
3.3). -/
def compareDigests (salts : Shares C Bit) : RunM hs C E G Unit := do
  let i := ctx.self
  let h := (← get).history
  let digests ← StateT.lift (localStep (C.terms.mapM fun T =>
    if i ∈ C.holders T then do hash.digest (vector 256 (salts T)) (← hash.history (h T))
    else pure zeroSeed))
  let inbox ← StateT.lift (exchange fun j => if j = i then none else some (.hashes digests))
  let digestOf := fun j => if j = i then digests else Msg.hashesOf (inbox j)
  StateT.lift (require (∀ T : C.Term, ∀ j ∈ C.holders T, ∀ j' ∈ C.holders T,
    (digestOf j)[C.terms.idxOf T]? = (digestOf j')[C.terms.idxOf T]? ∧
      (digestOf j)[C.terms.idxOf T]?.isSome))

end BuildingBlocks

/-- A multiplication tuple `([[x]], [[y]], [[z]])` of bit vectors of length `count`, from a reshare
in `mode`. -/
structure Tuple (C : Committee) where
  x : Shares C Bit
  y : Shares C Bit
  z : Shares C Bit
  count : ℕ
  mode : ReshareMode

end ThresholdLeanXmss.Dkg
