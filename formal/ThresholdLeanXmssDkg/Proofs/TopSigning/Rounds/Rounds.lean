module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Claim

/-!
# Games for top session emulation

The games replace honest parts and masked rows as in the proofs of PRAWNS Theorems 5.1 and 3.1.
They also track hidden queries, binding failures and failed bottom tree searches.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal
open EthLib.Base (listEquivByteArray)
open EthLib.Cryptography.SufCma (runIn)

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {ι : Type} {hs : OracleSpec ι} {C : Committee}

/-! ## The games between the two games of the claim -/

section Games

variable (hash : Tsig.Hash C (OracleComp (unifSpec + hs)))

/-- **A pad index** selects a top key, quorum, operator and randomizer or chain position. A
second opening can select another position on the same chain. -/
abbrev CellPadIndex (C : Committee) :=
  Fin (2 ^ LAYER_HEIGHT) × C.Quorum × Option (Fin V × Fin CHAIN_LENGTH) × C.Party

/-- The chain and the position of a point, or nothing for a randomizer point. -/
def pointCell : Tsig.Point → Option (Fin V × Fin CHAIN_LENGTH)
  | .chain _ _ l mu => some (l, mu)
  | .randomizer _ _ => none

/-- The keys of the operators of the coalition. -/
def coalitionKeys (D : Coalition C) (dealer : Tsig.Dealer C) (i : C.Party) : Option (Tsig.Keys C) :=
  if i ∈ D.1 then some (dealer.keys i) else none

/-- The part of honest operator `i` with the pads `pads` and the value `target` of `F` at the
point (PRAWNS, proof of Theorem 5.1, Game 2). -/
def idealTopPart (D : Coalition C) (pads : CellPadIndex C → Digest)
    (target : Tsig.SignerState C → Fin (2 ^ LAYER_HEIGHT) → Tsig.BottomTree → Tsig.Point →
      OracleComp (unifSpec + hs) Digest)
    (st : Tsig.SignerState C) (i : C.Party) (J : C.Quorum) (b : Fin (2 ^ LAYER_HEIGHT))
    (tree : Tsig.BottomTree) (x : Tsig.Point) : OracleComp (unifSpec + hs) Digest := do
  let value ← target st b tree x
  topSimulatedPart hash D (coalitionKeys D st.dealer) J tree.root
    (fun j => pads (b, J, pointCell x, j)) value i x

/-- The value `F(x)` on the seeds of the dealer. -/
def dealerTarget (st : Tsig.SignerState C) (_ : Fin (2 ^ LAYER_HEIGHT)) (_ : Tsig.BottomTree)
    (x : Tsig.Point) : OracleComp (unifSpec + hs) Digest :=
  Tsig.F hash st.dealer.seeds x

/-- The target is the dealer's randomizer value or the value that unmasks the top signature's
chain value under the public row. -/
def signatureTarget (top : GenTree) (st : Tsig.SignerState C) (b : Fin (2 ^ LAYER_HEIGHT))
    (tree : Tsig.BottomTree) : Tsig.Point → OracleComp (unifSpec + hs) Digest
  | .randomizer layer e => Tsig.F hash st.dealer.seeds (.randomizer layer e)
  | .chain _ _ l mu => pure (Tsig.unmask top.cpk[b][l] mu tree.topSignature.chainValues[l])

/-- The simulator recovers the codeword from the dealer's signature randomizer only at the
dealer's opening. -/
def dealerSearch (st : Tsig.SignerState C) (b : Fin (2 ^ LAYER_HEIGHT)) (tree : Tsig.BottomTree)
    (ρ' : Digest) : OracleComp (unifSpec + hs) (Option (Randomizer × Vector (Fin CHAIN_LENGTH) V)) := do
  let ρ ← Tsig.F hash st.dealer.seeds (.randomizer .top (topKey b))
  if ρ' = ρ then do
    let digest ← messageDigest hash.lanes st.dealer.publicParam .top (topKey b) tree.root.toArray
      tree.topSignature.randomizer
    pure ((codeword? digest).map fun x => (tree.topSignature.randomizer, x))
  else pure none

/-- The pads of the parts. -/
def samplePads : OracleComp (unifSpec + hs) (CellPadIndex C → Digest) :=
  (fun pads p => Tsig.lanes2 (pads p)) <$> liftM ($ᵗ (CellPadIndex C → BitVec 128) : ProbComp _)

/-- The forger samples uniform rows and commits to the dealer's opening at each top key. It can
use a spare uniform value when the bottom tree fails. -/
def dealerForgerTop (spare : Bool) (dealer : Tsig.Dealer C) : OracleComp (unifSpec + hs) GenTree := do
  let first ← liftM ($ᵗ (Fin (2 ^ LAYER_HEIGHT) × Fin V → BitVec 128) : ProbComp _)
  let second ← liftM ($ᵗ (Fin (2 ^ LAYER_HEIGHT) × Fin V → BitVec 128) : ProbComp _)
  let spares ← liftM ($ᵗ (Fin (2 ^ LAYER_HEIGHT) → BitVec 128) : ProbComp _)
  let opened ← ofFnInOrder (2 ^ LAYER_HEIGHT) fun b => do
    let ρ ← Tsig.F hash dealer.seeds (.randomizer .top (topKey b))
    if spare then do
      let tree ← Tsig.bottomTree hash dealer.publicParam dealer.seeds dealer.top b
      pure (if tree.isSome then ρ else Tsig.lanes2 (spares b))
    else pure ρ
  forgerTop hash dealer.publicParam dealer.top first second fun b => opened[b]

end Games

/-! ## The games with the hit event and the binding event -/

section Flags

variable (hash : Tsig.Hash C (OracleComp (unifSpec + HashSpec)))

/-- **A binding failure** occurs when an honest operator accepts parts whose sum differs from
the dealer's opening for the same commitment. -/
def bindingEvent (evalPart : Tsig.Point → OracleComp (unifSpec + HashSpec) Digest)
    (publicParam : PublicParam) (J : C.Quorum) (i : C.Party) (top : GenTree)
    (b : Fin (2 ^ LAYER_HEIGHT)) (parts : C.Party → Digest) (ρ : Digest) :
    OracleComp (unifSpec + HashSpec) Bool := do
  let own ← evalPart (.randomizer .top (topKey b))
  let ρ' := Tsig.combine J (Function.update parts i own)
  let c ← commitmentAt hash publicParam .top (topKey b) ρ'
  pure (decide (c = top.commitments[b] ∧ ρ' ≠ ρ))

variable (D : Coalition C)

/-- **A hidden input** uses a term seed that the coalition lacks or the pair key of two honest
operators. -/
def IsHiddenInput (dealer : Tsig.Dealer C) (input : HashInput) : Prop :=
  (∃ T : C.Term, (∀ i ∈ D.1, i ∉ C.holders T) ∧
    ∃ x, input = listEquivByteArray.symm (Tsig.prfInput (dealer.seeds T) x)) ∨
  (∃ p : C.Pair, p.1.1 ∉ D.1 ∧ p.1.2 ∉ D.1 ∧
    ∃ x message, ∃ J : C.Quorum,
      input = listEquivByteArray.symm (Tsig.maskInput (dealer.pairKeys p) x message J))

/-- A hash call of the forger at a hidden input. -/
def IsHiddenCall (dealer : Tsig.Dealer C) : (unifSpec + HashSpec).Domain → Prop
  | .inl _ => False
  | .inr input => IsHiddenInput D dealer input

/-- **A key collision** means that two distinct dealer keys have the same value, as in Game 1 of
the proof of PRAWNS Theorem 5.1. -/
def KeyCollision (dealer : Tsig.Dealer C) : Prop :=
  ¬ (C.terms.map dealer.seeds ++ (Finset.univ : Finset C.Pair).toList.map dealer.pairKeys).Nodup

/-- The operators of `topAnswerWith` with the binding event of each round 2 against the opened
value `F(A_rnd(top, b))` of the dealer. -/
def topFlagAnswerWith
    (evalPart : Tsig.SignerState C → C.Party → C.Quorum → Fin (2 ^ LAYER_HEIGHT) → Tsig.BottomTree →
      Tsig.Point → OracleComp (unifSpec + HashSpec) Digest)
    (search : Tsig.SignerState C → Fin (2 ^ LAYER_HEIGHT) → Tsig.BottomTree → Digest →
      OracleComp (unifSpec + HashSpec) (Option (Randomizer × Vector (Fin CHAIN_LENGTH) V)))
    (top : GenTree) (st : Tsig.SignerState C) :
    (request : TopRequest C) →
      OracleComp (unifSpec + HashSpec) ((TopSessionSpec C request × Bool) × Tsig.SignerState C)
  | .round1 i J b => (fun answer => ((answer.1, false), answer.2)) <$>
      topAnswerWith hash D evalPart search top st (.round1 i J b)
  | .round2 i J b parts =>
      if i ∈ D.1 ∨ i ∉ J.1 then pure ((none, false), st) else do
        let (tree, st) ← Tsig.bottomOnce hash st b
        match tree with
        | none => pure ((none, false), st)
        | some tree => do
            let ρ ← Tsig.F hash st.dealer.seeds (.randomizer .top (topKey b))
            let bad ← bindingEvent hash (evalPart st i J b tree) st.dealer.publicParam J i top b
              parts ρ
            let values ← topSignRound2 hash (evalPart st i J b tree) (search st b tree)
              st.dealer.publicParam J i top b parts
            pure ((values, bad), st)

/-- The game carries the hit and binding flags along with the operator state and request log. -/
abbrev FlagM (C : Committee) := StateT (Bool × Bool) (GameM HashSpec C)

/-- The forgery game with top sessions as `topGameWith`, with two flags. The hit flag starts as a
key collision and records each hash call of the forger at a hidden input. The binding flag records
the binding event of each round 2. The output is the forgery test and the two flags. -/
def topFlagGameWith {α : Type}
    (makeTop : Tsig.Dealer C → OracleComp (unifSpec + HashSpec) (GenTree × α))
    (answer : α → GenTree → Tsig.SignerState C → (request : TopRequest C) →
      OracleComp (unifSpec + HashSpec) ((TopSessionSpec C request × Bool) × Tsig.SignerState C))
    (B : TopForger HashSpec C) : OracleComp (unifSpec + HashSpec) (Bool × Bool × Bool) := do
  let (out, st) ← (Tsig.scheme C hash).keyGen
  let (top, values) ← makeTop st.dealer
  let forgerCalls : QueryImpl (unifSpec + HashSpec) (FlagM C) := fun t =>
    StateT.mk fun flags => (·, (flags.1 || decide (IsHiddenCall D st.dealer t), flags.2)) <$>
      QueryImpl.ofLift (unifSpec + HashSpec) (GameM HashSpec C) t
  let operators : QueryImpl (Tsig.OperatorSpec C) (FlagM C) := fun request =>
    StateT.lift (staticOperators hash request)
  let topOperators : QueryImpl (TopSessionSpec C) (FlagM C) := fun request =>
    StateT.mk fun flags => StateT.mk fun st => do
      let ((value, bad), st) ← liftM (answer values top st request)
      pure ((value, (flags.1, flags.2 || bad)), st)
  let run : FlagM C Tsig.Forgery := do
    let coalition ← StateT.lift (corruptCoalition hash D)
    simulateQ (forgerCalls + (operators + topOperators)) (B.main ⟨out.publicKey, top, coalition⟩)
  let (((forgery, hit, bound), _), log) ←
    ((run.run (decide (KeyCollision st.dealer), false)).run st).run
  let win ← Tsig.checkForgery (Tsig.scheme C hash) out st (forgery, log)
  pure (win, hit, bound)

/-- **The parts game** uses the dealer's top tree, simulated parts and the honest search, as in
the transition between Games 1 and 2 of the proof of PRAWNS Theorem 5.1. -/
def partsFlagGame (B : TopForger HashSpec C) : OracleComp (unifSpec + HashSpec) (Bool × Bool × Bool) :=
  topFlagGameWith hash D
    (fun dealer => do
      let top ← dealerTree hash dealer.publicParam dealer.seeds .top
      let pads ← samplePads
      pure (top, pads))
    (fun pads => topFlagAnswerWith hash D (idealTopPart hash D pads (dealerTarget hash))
      (realTopSearch hash)) B

/-- **The search game** replaces the honest search with the simulator, which refuses a different
opening. -/
def searchFlagGame (B : TopForger HashSpec C) : OracleComp (unifSpec + HashSpec) (Bool × Bool × Bool) :=
  topFlagGameWith hash D
    (fun dealer => do
      let top ← dealerTree hash dealer.publicParam dealer.seeds .top
      let pads ← samplePads
      pure (top, pads))
    (fun pads => topFlagAnswerWith hash D (idealTopPart hash D pads (dealerTarget hash))
      (dealerSearch hash)) B

/-- **The rows game** gets its targets from uniform top rows and dealer signatures. A switch
selects a spare commitment for each failed bottom tree. -/
def rowsFlagGame (spare : Bool) (B : TopForger HashSpec C) :
    OracleComp (unifSpec + HashSpec) (Bool × Bool × Bool) :=
  topFlagGameWith hash D
    (fun dealer => do
      let top ← dealerForgerTop hash spare dealer
      let pads ← samplePads
      pure (top, pads))
    (fun pads top => topFlagAnswerWith hash D (idealTopPart hash D pads (signatureTarget hash top))
      (dealerSearch hash) top) B

end Flags

/-! ## The steps -/

/-- An outcome with flags is a win of the forger or a hit. -/
def winOrHit (outcome : Bool × Bool × Bool) : Bool := outcome.1 || outcome.2.1

/-- An outcome with flags is a win of the forger, a hit or the binding event. -/
def anyFlag (outcome : Bool × Bool × Bool) : Bool := outcome.1 || outcome.2.1 || outcome.2.2

/-- `accepts` of a map is the probability of the event in the run. -/
theorem accepts_map_eq (cache : HashSpec.QueryCache) {α : Type} (f : α → Bool)
    (game : OracleComp (unifSpec + HashSpec) α) :
    accepts cache (f <$> game) = (Pr{let x ← runIn (lazyFrom cache) game}[f x = true]).toReal := by
  have h : runIn (lazyFrom cache) (f <$> game) = f <$> runIn (lazyFrom cache) game := by
    simp only [runIn, simulateQ_map, StateT.run'_eq, StateT.run_map, map_bind, Functor.map_map]
  rw [accepts, h, prEvent_map]

/-- The union bound for the three outcomes of a game with flags. -/
private theorem accepts_anyFlag_le (cache : HashSpec.QueryCache)
    (game : OracleComp (unifSpec + HashSpec) (Bool × Bool × Bool)) :
    accepts cache (anyFlag <$> game) ≤
      accepts cache ((·.1) <$> game) + accepts cache ((·.2.1) <$> game) +
        accepts cache ((·.2.2) <$> game) := by
  simp only [accepts_map_eq]
  set mx := runIn (lazyFrom cache) game
  have hor : Pr{let x ← mx}[anyFlag x = true] ≤
      Pr{let x ← mx}[x.1 = true] + Pr{let x ← mx}[x.2.1 = true] + Pr{let x ← mx}[x.2.2 = true] := by
    have h1 := prEvent_or_le mx (fun x => x.1 = true ∨ x.2.1 = true) (fun x => x.2.2 = true)
    have h2 := prEvent_or_le mx (fun x => x.1 = true) (fun x => x.2.1 = true)
    have heq : Pr{let x ← mx}[anyFlag x = true] =
        Pr{let x ← mx}[(x.1 = true ∨ x.2.1 = true) ∨ x.2.2 = true] := by
      simp only [anyFlag, Bool.or_eq_true]
    rw [heq]
    exact h1.trans (add_le_add h2 le_rfl)
  have hfin : ∀ (p : Bool × Bool × Bool → Prop), Pr{let x ← mx}[p x] ≠ ⊤ := fun p =>
    ne_top_of_le_ne_top one_ne_top (prEvent_le_one _)
  rw [← ENNReal.toReal_add (hfin _) (hfin _), ← ENNReal.toReal_add (by
    exact ENNReal.add_ne_top.2 ⟨hfin _, hfin _⟩) (hfin _)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hfin _, hfin _⟩, hfin _⟩) hor

section Steps

variable (Th : HashInput → HashOutput)

local notation "romH" => Tsig.romHash C

/-- **The parts comparison** bounds a real win by a win or a hit with simulated parts. It adapts
Games 1 and 2 of PRAWNS Theorem 5.1 to the random oracle. -/
def TopPartsHop : Prop :=
  ∀ (D : Coalition C) (B : TopForger HashSpec C),
    accepts (baseCache Th) (topForgeryGame romH D B) ≤
      accepts (baseCache Th) (winOrHit <$> partsFlagGame romH D B)

/-- **The search comparison** bounds the effect of replacing the honest search by the
probability of a binding failure. -/
def TopSearchHop : Prop :=
  ∀ (D : Coalition C) (B : TopForger HashSpec C),
    accepts (baseCache Th) (winOrHit <$> partsFlagGame romH D B) ≤
      accepts (baseCache Th) (anyFlag <$> searchFlagGame romH D B)

/-- **The row comparison** exchanges dealer rows for uniform rows after the simulator fixes the
opened chain positions. The bijection follows Game 3 in the proof of PRAWNS Theorem 3.1. -/
def TopRowsHop : Prop :=
  ∀ (D : Coalition C) (B : TopForger HashSpec C),
    accepts (baseCache Th) (anyFlag <$> searchFlagGame romH D B) =
      accepts (baseCache Th) (anyFlag <$> rowsFlagGame romH D false B)

/-- **The spare commitment bound** charges one failed search when a spare value replaces the
opening of a failed bottom tree. -/
def TopSpareHop : Prop :=
  ∀ (D : Coalition C) (B : TopForger HashSpec C),
    accepts (baseCache Th) (anyFlag <$> rowsFlagGame romH D false B) ≤
      accepts (baseCache Th) (anyFlag <$> rowsFlagGame romH D true B) + 2 ^ LAYER_HEIGHT * searchFailure

/-- **The win identity** equates the rows game's win probability with the dealer-game advantage
of `topReduction`. -/
def TopWinIdentity : Prop :=
  ∀ (D : Coalition C) (B : TopForger HashSpec C),
    accepts (baseCache Th) ((·.1) <$> rowsFlagGame romH D true B) =
      (Tsig.advantage (Tsig.scheme C romH) (baseModel Th) (topReduction romH D B)).toReal

/-- **The binding identity** equates the rows game's binding probability with that of the
binding game. -/
def TopBindIdentity : Prop :=
  ∀ (D : Coalition C) (B : TopForger HashSpec C),
    accepts (baseCache Th) ((·.2.2) <$> rowsFlagGame romH D true B) =
      accepts (baseCache Th) (topBindingGame romH D B)

/-- **The hit bound** charges dealer key collisions and forger queries at hidden inputs. -/
def TopHitBound : Prop :=
  ∀ (D : Coalition C) (B : TopForger HashSpec C) (q : ℕ),
    (∀ out, IsQueryBoundP (B.main out) (IsTopForgerHash HashSpec C) q) →
      accepts (baseCache Th) ((·.2.1) <$> rowsFlagGame romH D true B) ≤
        ((q * (termCount C + C.n ^ 2) + (termCount C + C.n ^ 2) ^ 2 : ℕ) : ℝ) / 2 ^ 256

/-- `topSessionEmulation` from the steps and the union bound. -/
theorem topSessionEmulation_of_steps (parts : TopPartsHop (C := C) Th)
    (search : TopSearchHop (C := C) Th) (rows : TopRowsHop (C := C) Th)
    (spare : TopSpareHop (C := C) Th) (win : TopWinIdentity (C := C) Th)
    (bind : TopBindIdentity (C := C) Th) (hit : TopHitBound (C := C) Th) :
    topSessionEmulation (C := C) Th := by
  intro D B q hq
  have ha := parts D B
  have hb := search D B
  have hc := rows D B
  have hd := spare D B
  have hu := accepts_anyFlag_le (baseCache Th) (rowsFlagGame romH D true B)
  have he := win D B
  have hg := bind D B
  have hf := hit D B q hq
  unfold topSessionError
  linarith

end Steps

end ThresholdLeanXmss.Dkg.TreeGeneration
