module

public import ThresholdLeanXmss.Scheme
public import LeanXmss.Statement

@[expose] public section

/-!
# The functionalities

The parts of the model that only the proofs use. These are the functionalities of GS20 for
replicated sharing, the programs in their hybrid models, the trusted dealers, the simulator of a
functionality and the threshold PRF game of PRAWNS, Figure 1. The hybrids model the delivery before
the vote. The real game votes after the seed generation and after each whole run of a tree.
-/

set_option autoImplicit false

open OracleComp OracleSpec HashSig LeanXmss

noncomputable section

namespace ThresholdLeanXmss

variable {C : Committee} {E : Type} {ι : Type} {G : OracleSpec ι}

/-- A call to the functionality of the hybrid model. -/
def call (input : ι) : PartyM C E G (G input) :=
  OptionT.lift (OracleComp.lift (OracleSpec.query (spec := PartySpec C E G) (Sum.inr input)))

/-- Operator `i` with no keys, for the building blocks that read only `self`. -/
def localContext (i : C.Party) : Context C := ⟨i, ⟨0, fun _ => 0, fun _ => 0⟩, ⟨fun _ => 0, fun _ => 0⟩⟩

/-- One call of `Rand` with the stream index `idx`, for `count` elements of the check field or for
`count` bits. -/
inductive RandCall
  | elements (idx count : ℕ)
  | bits (idx count : ℕ)

/-- The stream bits of one key that a call reads. -/
def RandCall.streamBits : RandCall → ℕ
  | .elements _ count => elementBits * count
  | .bits _ count => count

/-- The output of one call, over `E` or over bits. -/
abbrev RandOutput (C : Committee) (E : Type) := PrssOutput C E ⊕ PrssOutput C Bit

section BuildingBlocks

variable [Field E] [Algebra Bit E] (K : Constants C E) (ctx : Context C)

/-- The `count` positions of a PRSS output, and zero at every other position. -/
def clipOutput {R : Type} [Zero R] (count : ℕ) (o : PrssOutput C R) : PrssOutput C R :=
  (fun T g => if g < count then o.1 T g else 0, fun j g => if g < count then o.2 j g else 0)

/-- One call of `Rand` from the PRSS keys of `ctx`, with a fresh round label. -/
def randCall : RandCall → RunM C E G (RandOutput C E)
  | .elements idx count => do
      pure (.inl (clipOutput count (← prssRandomness ctx (elementCodec K) idx count)))
  | .bits idx count => do
      pure (.inr (clipOutput count (← prssRandomness ctx bitCodec idx count)))

end BuildingBlocks

/-- The identity on `width` input bits. -/
def Circuit.identity (width : ℕ) : Circuit := ⟨[], (List.range width).map fun k => ⟨[k], 0⟩⟩

attribute [local instance] Classical.propDecidable

/-! ## Secure computation -/

/-- A simulator with the oracles `S`. It starts from the inputs of the corrupt operators and the
auxiliary input, answers the leaks of a functionality, and ends with an output of the type of the
state of the adversary. -/
structure Simulator {κ : Type} (S : OracleSpec κ) (I L R σ : Type) where
  State : Type
  start : (C.Party → Option I) → Aux → OracleComp S State
  answer : State → L → OracleComp S (State × R)
  output : State → OracleComp S σ

/-! ## Programs in the hybrid models of GS20 -/

section Hybrid

variable [Field E] [Algebra Bit E] (K : Constants C E)

/-- The functionalities of the check, namely `F_coin`, `F_extendMult`, and `F_rand` over `E` and over
bits. -/
abbrev CheckSpec (C : Committee) (E : Type) :=
  CallSpec ((ℕ ⊕ List (Product C E)) ⊕ (ℕ ⊕ ℕ)) ((List E ⊕ Shares C E) ⊕ (PrssOutput C E ⊕ PrssOutput C Bit))

/-- The building blocks of the check as calls.
Each call takes one round label, as each real building block does. -/
def hybridCheckBuildingBlocks (i : C.Party) : CheckBuildingBlocks C E (CheckSpec C E) where
  coin count := do
    let _ ← freshLabel
    let some (.inl (.inl values)) ← StateT.lift (call (.inl (.inl count))) | StateT.lift failure
    pure values
  extendMult products := do
    let _ ← freshLabel
    let some (.inl (.inr z)) ← StateT.lift (call (.inl (.inr products))) | StateT.lift failure
    record K (localContext i) (elementCodec K) .peer z products.length
    pure z
  randElements count := do
    let _ ← freshLabel
    let some (.inr (.inl randomness)) ← StateT.lift (call (.inr (.inl count))) | StateT.lift failure
    pure randomness
  randBits count := do
    let _ ← freshLabel
    let some (.inr (.inr randomness)) ← StateT.lift (call (.inr (.inr count))) | StateT.lift failure
    pure randomness

/-- The values that the reshares of the tuples fill, which start the running values of the check. -/
def filledHistory (i : C.Party) (tuples : List (Tuple C)) (T : C.Term) : List Bit :=
  if i ∈ C.holders T then tuples.flatMap fun τ =>
    ((List.range τ.count).filter fun g => (filler K τ.mode T g).isSome).map (τ.z T)
  else []

/-- The steps of the check of `count` tuple bits. -/
def checkRounds (count : ℕ) : ℕ := 2 * halvings count + 8

end Hybrid

/-- `Combine'` of the parts of a quorum and `F(msk, x)` under `KeyGen'`. -/
def tprfCorrectnessRun (J : C.Quorum) (x : Point) (ec : Message) : OracleComp (WorldSpec C) Bool := free do
  let (_, seeds, keys) ← liftComp prawnsKeyGen _
  let parts ← liftComp (OverPermutation.sequenceFin fun i => eval (keys i) i J x ec) _
  let value ← liftComp (prfValue seeds x) _
  pure (decide (combine J parts = value))

section CheckField

variable [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

/-- `0` as the default element of the check field. -/
@[reducible] def inhabitedField : Inhabited E := ⟨0⟩

attribute [local instance] inhabitedField

/-! ## Functionalities of GS20 for replicated sharing -/

section Functionalities

variable {I O L R : Type}

/-- A leak to the adversary and its reply. -/
def leak (l : L) : OracleComp (LocalSpec C + (L →ₒ R)) R :=
  OracleComp.lift (OracleSpec.query (spec := LocalSpec C + (L →ₒ R)) (Sum.inr l))

/-- A uniform sample. -/
def sample (β : Type) [SampleableType β] : OracleComp (LocalSpec C + (L →ₒ R)) β := liftComp ($ᵗ β) _

/-- Each term from its first honest holder. -/
def reconstruct {α : Type} [Inhabited α] (views : C.Party → Option (C.Term → α)) : C.Term → α := fun T =>
  ((C.parties.filterMap fun i => if i ∈ C.holders T then views i else none).head?.map (· T)).getD default

/-- The value of a replicated sharing at position `g`. -/
def shareValue {R : Type} [AddCommMonoid R] (v : Shares C R) (g : ℕ) : R := ∑ T, v T g

/-- The honest holders of term `T` agree on it. -/
def ConsistentAt {α : Type} (D : C.Coalition) (views : C.Party → C.Term → α) (T : C.Term) : Prop :=
  ∀ i ∈ C.holders T, ∀ j ∈ C.holders T, i ∉ D.1 → j ∉ D.1 → views i T = views j T

/-- The honest holders of each term agree on it. -/
def Consistent {α : Type} (D : C.Coalition) (views : C.Party → C.Term → α) : Prop :=
  ∀ T, ConsistentAt D views T

/-- The first honest input. -/
def firstInput [Inhabited I] (inputs : C.Party → Option I) : I := (C.parties.filterMap inputs).headD default

/-- The terms of a replicated sharing of `count` positions that the corrupt operators know, and zero
elsewhere. -/
def knownView {R : Type} [Zero R] (D : Finset C.Party) (count : ℕ) (v : Shares C R) : Shares C R :=
  fun T g => if KnownTo D T ∧ g < count then v T g else 0

/-- `F_rand` (GS20, Functionality 1) for `count` positions, with the pair streams of a zero sharing
(CDI05). The adversary chooses the terms and the pair streams that a corrupt operator knows. -/
def Frand (R : Type) [AddCommGroup R] [SampleableType R] :
    Functionality C ℕ (PrssOutput C R) Unit (Shares C R × (C.Party → C.Party → ℕ → R)) where
  run coalition inputs := do
    let D := coalition.1
    let count := firstInput inputs
    let (known, knownPairs) ← leak ()
    let fresh ← sample (C.Term → Fin count → R)
    let freshPair ← sample (C.Pair → Fin count → R)
    let extend := fun (v : Fin count → R) (g : ℕ) => if h : g < count then v ⟨g, h⟩ else 0
    let r : Shares C R := fun T => if KnownTo D T then known T else extend (fresh T)
    let Z : C.Party → C.Party → ℕ → R := fun i j =>
      if h : i = j then fun _ => 0 else if j ∈ D then knownPairs j i else extend (freshPair (C.pairOf i j h))
    pure fun i => if i ∈ D then none else some (fun T => if i ∈ C.holders T then r T else fun _ => 0, Z i)

/-- `F_coin` (GS20, Functionality 5) for `count` values, with selective abort. -/
def Fcoin [SampleableType E] : Functionality C ℕ (List E) (List E) (Finset C.Party) where
  run coalition inputs := do
    let D := coalition.1
    let count := firstInput inputs
    let values ← sample (Fin count → E)
    let receivers ← leak (List.ofFn values)
    pure fun i => if i ∉ D ∧ i ∈ receivers then some (List.ofFn values) else none

/-- `F_mult` (GS20, Functionalities 7 and 9) with a replicated output and the additive attack `d`
(KPPS23, CGH+18). A corrupt operator that fills a term gives each honest holder its own copy by
`offset`, and the adversary names the honest receivers (GL05). -/
def Fmult {In Lk : Type} [Inhabited In] [Field R] [SampleableType R] (count : In → ℕ)
    (filled : In → C.Term → ℕ → Option C.Party) (share : C.Party → In → ℕ → R)
    (view : Finset C.Party → (C.Party → Option In) → Lk) :
    Functionality C In (Shares C R) Lk ((ℕ → R) × Shares C R × (C.Party → Shares C R) × Finset C.Party) where
  run coalition inputs := do
    let D := coalition.1
    let input := firstInput inputs
    let width := count input
    let (d, known, offset, receivers) ← leak (view D inputs)
    let fresh ← sample (C.Term → Fin width → R)
    let base : Shares C R := fun T g =>
      if KnownTo D T then known T g else if h : g < width then fresh T ⟨g, h⟩ else 0
    let product := fun g => ∑ i ∈ Finset.univ.filter (· ∉ D), ((inputs i).map fun x => share i x g).getD 0
    let z : Shares C R := fun T g => if lackedTerm D = some T then
      product g + d g - ∑ T' ∈ Finset.univ.erase T, base T' g else base T g
    pure fun i => if i ∈ D ∨ i ∉ receivers then none else
      some fun T g => if i ∈ C.holders T ∧ g < width then
        z T g + (if ∃ j ∈ D, filled input T g = some j then offset i T g else 0) else 0

/-- The kind and the length of an inner product. -/
def Product.shape : Product C E → Bool × ℕ
  | .replicated _ _ count => (true, count)
  | .shamir _ _ count => (false, count)

def Product.replicatedParts : Product C E → Shares C E × Shares C E
  | .replicated x y _ => (x, y)
  | .shamir .. => (fun _ _ => 0, fun _ _ => 0)

def Product.shamirParts : Product C E → (ℕ → E) × (ℕ → E)
  | .shamir x y _ => (x, y)
  | .replicated .. => (fun _ => 0, fun _ => 0)

/-- The Lagrange weight of `α_l` at `x` among the points of `S`. -/
def lagrangeAt (K : Constants C E) (S : Finset C.Party) (x : E) (l : C.Party) : E :=
  ∏ k ∈ S.erase l, (x - K.point k) / (K.point l - K.point k)

/-- The value at `x` of the polynomial through the shares of the first `t` honest operators. -/
def interpolate (K : Constants C E) (D : Finset C.Party) (share : C.Party → E) (x : E) : E :=
  let S := ((C.parties.filter (· ∉ D)).take C.t).toFinset
  ∑ l ∈ S, lagrangeAt K S x l * share l

/-- `F_extendMult` (GS20, Functionality 9) for inner products. It leaks to each corrupt operator only
its own shares, namely its Shamir shares and its known terms. -/
def FextendMult [SampleableType E] (K : Constants C E) : Functionality C (List (Product C E)) (Shares C E)
    (C.Party → List (Product C E)) ((ℕ → E) × Shares C E × (C.Party → Shares C E) × Finset C.Party) :=
  Fmult List.length (fun _ => filler K .peer)
    (fun i products g => match products[g]? with | some p => productShare K (localContext i) p | none => 0)
    (fun D inputs c =>
      if c ∉ D then [] else (firstInput inputs).zipIdx.map fun (p, g) =>
        let entry := fun i => (inputs i).bind (·[g]?)
        match p with
        | .replicated _ _ count =>
            .replicated (knownView D count (reconstruct fun i => (entry i).map (·.replicatedParts.1)))
              (knownView D count (reconstruct fun i => (entry i).map (·.replicatedParts.2))) count
        | .shamir _ _ count =>
            .shamir (fun k => if k < count then
                interpolate K D (fun i => (((entry i).map (·.shamirParts.1)).getD fun _ => 0) k) (K.point c) else 0)
              (fun k => if k < count then
                interpolate K D (fun i => (((entry i).map (·.shamirParts.2)).getD fun _ => 0) k) (K.point c) else 0)
              count)

/-- Tuple `k` of the honest views, each term from its first honest holder. -/
def tupleAt (views : C.Party → Option (List (Tuple C))) (k : ℕ) : Tuple C :=
  let at_ := fun i => (views i).bind (·[k]?)
  ⟨reconstruct fun i => (at_ i).map (·.x), reconstruct fun i => (at_ i).map (·.y),
    reconstruct fun i => (at_ i).map (·.z), (((firstInput views)[k]?).map (·.count)).getD 0,
    (((firstInput views)[k]?).map (·.mode)).getD .peer⟩

/-- The value of the input wires of a job, from the honest views. -/
def inputValue (input : C.Term → List Bit) : List Bit :=
  (List.range ((C.terms.map fun T => (input T).length).foldl max 0)).map fun g => ∑ T, (input T).getD g 0

/-- The sum of two functionalities. All honest operators call the same one. -/
def Functionality.sum {I₁ O₁ L₁ R₁ I₂ O₂ L₂ R₂ : Type} [Inhabited R₁] [Inhabited R₂]
    (F₁ : Functionality C I₁ O₁ L₁ R₁) (F₂ : Functionality C I₂ O₂ L₂ R₂) :
    Functionality C (I₁ ⊕ I₂) (O₁ ⊕ O₂) (L₁ ⊕ L₂) (R₁ ⊕ R₂) where
  run coalition inputs :=
    let left : QueryImpl (LocalSpec C + (L₁ →ₒ R₁)) (OracleComp (LocalSpec C + (L₁ ⊕ L₂ →ₒ R₁ ⊕ R₂))) :=
      (fun t => OracleComp.lift (OracleSpec.query (spec := LocalSpec C + (L₁ ⊕ L₂ →ₒ R₁ ⊕ R₂)) (Sum.inl t))) +
      (fun (l : L₁) => do
        match ← leak (C := C) (R := R₁ ⊕ R₂) (Sum.inl l : L₁ ⊕ L₂) with
        | .inl r => pure r
        | .inr _ => pure default)
    let right : QueryImpl (LocalSpec C + (L₂ →ₒ R₂)) (OracleComp (LocalSpec C + (L₁ ⊕ L₂ →ₒ R₁ ⊕ R₂))) :=
      (fun t => OracleComp.lift (OracleSpec.query (spec := LocalSpec C + (L₁ ⊕ L₂ →ₒ R₁ ⊕ R₂)) (Sum.inl t))) +
      (fun (l : L₂) => do
        match ← leak (C := C) (R := R₁ ⊕ R₂) (Sum.inr l : L₁ ⊕ L₂) with
        | .inr r => pure r
        | .inl _ => pure default)
    if ∀ i, ∀ x ∈ inputs i, x.isLeft then
      (fun out i => (out i).map Sum.inl) <$> simulateQ left (F₁.run coalition fun i => (inputs i).bind Sum.getLeft?)
    else if ∀ i, ∀ x ∈ inputs i, x.isRight then
      (fun out i => (out i).map Sum.inr) <$> simulateQ right (F₂.run coalition fun i => (inputs i).bind Sum.getRight?)
    else pure fun _ => none

/-- The PRSS keys of operator `i` from the keys of the terms and of the pairs. -/
def dealtPrssKeys (term : C.Term → HashOutput) (pair : C.Pair → HashOutput) (i : C.Party) : PrssKeys C :=
  ⟨fun T => if i ∈ C.holders T then term T else 0,
    fun j => if h : j = i then 0 else pair (C.pairOf i j (Ne.symm h))⟩

end Functionalities

/-! ## The trusted dealer -/

instance instInhabitedKeys : Inhabited (Keys C) := ⟨⟨0, fun _ => 0, fun _ => 0⟩⟩

/-- `F_seedGen`, the trusted dealer of PRAWNS `KeyGen'` with selective abort. It leaks `P` and the
corrupt keys, and the adversary names the honest receivers. -/
def FseedGen : Functionality C Unit (Keys C) (PublicParameter × (C.Party → Option (Keys C))) (Finset C.Party) where
  run coalition _ := do
    let D := coalition.1
    let (parameter, _, keys) ← liftComp prawnsKeyGen _
    let receivers ← leak (parameter, fun i => if i ∈ D then some (keys i) else none)
    pure fun i => if i ∉ D ∧ i ∈ receivers then some (keys i) else none

/-- The dealer computes a tree in the clear with the circuits, and logs the openings of each batch
of each ceremony. -/
def dealerCeremony (circuits : Circuits) (settings : Settings) (parameter : PublicParameter)
    (seed : C.Term → HashOutput) (top : TopTree) (tree : Tree) :
    OracleComp (RoSpec C) (Option TreeOutput × List (List (List Bit))) :=
  (ceremonyOutput (m := WriterT (List (List (List Bit))) (OracleComp (RoSpec C))) (fun oa => liftM (tweakable (C := C) oa))
    parameter (batched settings.batchSize fun jobs => do
      let outputs ← liftM (jobs.mapM (evalJob circuits parameter seed))
      tell [outputs]
      pure (some outputs)) top tree).run

/-- The functionalities of the check. -/
def checkFunctionalities [SampleableType E] (K : Constants C E) :
    Functionality C ((ℕ ⊕ List (Product C E)) ⊕ (ℕ ⊕ ℕ)) ((List E ⊕ Shares C E) ⊕ (PrssOutput C E ⊕ PrssOutput C Bit))
      ((List E ⊕ (C.Party → List (Product C E))) ⊕ (Unit ⊕ Unit))
      ((Finset C.Party ⊕ ((ℕ → E) × Shares C E × (C.Party → Shares C E) × Finset C.Party)) ⊕
        ((Shares C E × (C.Party → C.Party → ℕ → E)) ⊕ (Shares C Bit × (C.Party → C.Party → ℕ → Bit)))) :=
  ((Fcoin (E := E)).sum (FextendMult K)).sum ((Frand E).sum (Frand Bit))

/-- The reply of an honest adversary to the functionalities of the check. -/
def checkReply : (List E ⊕ (C.Party → List (Product C E))) ⊕ (Unit ⊕ Unit) →
    (Finset C.Party ⊕ ((ℕ → E) × Shares C E × (C.Party → Shares C E) × Finset C.Party)) ⊕
      ((Shares C E × (C.Party → C.Party → ℕ → E)) ⊕ (Shares C Bit × (C.Party → C.Party → ℕ → Bit)))
  | .inl (.inl _) => .inl (.inl Finset.univ)
  | .inl (.inr _) => .inl (.inr (0, 0, 0, Finset.univ))
  | .inr (.inl _) => .inr (.inl (0, 0))
  | .inr (.inr _) => .inr (.inr (0, 0))

/-! ## The threshold PRF game -/

/-- The oracles of PRAWNS, Figure 1, namely `OCorrupt`, `OEval` with the quorum, and `OChallenge`. -/
inductive TprfQuery (C : Committee)
  | corrupt (i : C.Party)
  | eval (i : C.Party) (J : C.Quorum) (x : Point) (ec : Message)
  | challenge (x : Point)

def TprfSpec (C : Committee) : OracleSpec (TprfQuery C)
  | .corrupt _ => Option (Keys C)
  | .eval .. => Option Digest
  | .challenge _ => Option Digest

end CheckField

end ThresholdLeanXmss
