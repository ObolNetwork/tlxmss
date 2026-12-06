module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Rounds.Rounds
public import ThresholdLeanXmssDkg.Proofs.TreeGeneration.CacheDomains
public import EthLib.Cryptography.Proofs.HashSig.Interchange

/-!
# Spare commitments for failed bottom trees

Replacing the opening of a failed bottom tree costs at most the sum of the search failure bounds
over the bottom trees.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal
open EthLib.Cryptography.SufCma (runIn)

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee}

/-! ## Two continuations that agree off a bad prefix -/

/-- Two continuations of one prefix that agree off a bad output of the prefix give each event
probabilities that differ by at most the probability of the bad output. -/
theorem prEvent_bind_le_add_of_eq {α β : Type} (mx : ProbComp α) (k₁ k₂ : α → ProbComp β)
    (bad : α → Prop) (h : ∀ x, ¬ bad x → k₁ x = k₂ x) (p : β → Prop) :
    Pr{let y ← mx >>= k₁}[p y] ≤ Pr{let y ← mx >>= k₂}[p y] + Pr{let x ← mx}[bad x] := by
  rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum, prEvent_eq_tsum_ite, ← tsum_add]
  refine tsum_le_tsum fun x => ?_
  by_cases hx : bad x
  · simp only [hx, ite_true]
    exact (mul_le_of_le_one_right' (prEvent_le_one _)).trans le_add_self
  · simp only [hx, ite_false, h x hx, add_zero, le_refl]

/-- `runIn` of the lazy random oracle on a bind runs the prefix, then the rest from its cache. -/
theorem runIn_lazyFrom_bind {α β : Type} (cache : HashSpec.QueryCache)
    (oa : OracleComp (unifSpec + HashSpec) α) (f : α → OracleComp (unifSpec + HashSpec) β) :
    runIn (lazyFrom cache) (oa >>= f) =
      (simulateQ HashSpec.romImpl oa).run cache >>= fun z =>
        (simulateQ HashSpec.romImpl (f z.1)).run' z.2 := by
  simp only [runIn, lazyFrom, pure_bind]
  exact run'_simulateQ_romImpl_bind oa f cache

/-- `accepts` of two games with one prefix whose continuations agree off a bad output of the
prefix. -/
theorem accepts_bind_le_add_of_eq {α : Type} (cache : HashSpec.QueryCache)
    (pre : OracleComp (unifSpec + HashSpec) α) (k₁ k₂ : α → OracleComp (unifSpec + HashSpec) Bool)
    (bad : α → Prop) (h : ∀ x, ¬ bad x → k₁ x = k₂ x) :
    accepts cache (pre >>= k₁) ≤ accepts cache (pre >>= k₂) +
      (Pr{let x ← runIn (lazyFrom cache) pre}[bad x]).toReal := by
  have hle := prEvent_bind_le_add_of_eq ((simulateQ HashSpec.romImpl pre).run cache)
    (fun z => (simulateQ HashSpec.romImpl (k₁ z.1)).run' z.2)
    (fun z => (simulateQ HashSpec.romImpl (k₂ z.1)).run' z.2) (fun z => bad z.1)
    (fun z hz => by rw [h z.1 hz]) (· = true)
  have hbad : Pr{let x ← runIn (lazyFrom cache) pre}[bad x] =
      Pr{let z ← (simulateQ HashSpec.romImpl pre).run cache}[bad z.1] := by
    simp only [runIn, lazyFrom, pure_bind, StateT.run'_eq, prEvent_map]
    rfl
  unfold accepts
  rw [runIn_lazyFrom_bind, runIn_lazyFrom_bind, hbad]
  have hfin : ∀ {γ : Type} (mx : ProbComp γ) (q : γ → Prop), Pr{let x ← mx}[q x] ≠ ⊤ := fun mx q =>
    ne_top_of_le_ne_top one_ne_top (prEvent_le_one _)
  rw [← ENNReal.toReal_add (hfin _ _) (hfin _ _)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin _ _, hfin _ _⟩) hle

/-! ## The game with flags as a prefix and a rest -/

section Form

variable (hash : Tsig.Hash C (OracleComp (unifSpec + HashSpec))) (D : Coalition C)

/-- The rest of `topFlagGameWith` after `KeyGen` and the top tree with its values. -/
def flagTail {α : Type}
    (answer : α → GenTree → Tsig.SignerState C → (request : TopRequest C) →
      OracleComp (unifSpec + HashSpec) ((TopSessionSpec C request × Bool) × Tsig.SignerState C))
    (B : TopForger HashSpec C) (x : Tsig.PublicOutput × Tsig.SignerState C) (tv : GenTree × α) :
    OracleComp (unifSpec + HashSpec) (Bool × Bool × Bool) := do
  let forgerCalls : QueryImpl (unifSpec + HashSpec) (FlagM C) := fun t =>
    StateT.mk fun flags => (·, (flags.1 || decide (IsHiddenCall D x.2.dealer t), flags.2)) <$>
      QueryImpl.ofLift (unifSpec + HashSpec) (GameM HashSpec C) t
  let operators : QueryImpl (Tsig.OperatorSpec C) (FlagM C) := fun request =>
    StateT.lift (staticOperators hash request)
  let topOperators : QueryImpl (TopSessionSpec C) (FlagM C) := fun request =>
    StateT.mk fun flags => StateT.mk fun st => do
      let ((value, bad), st) ← liftM (answer tv.2 tv.1 st request)
      pure ((value, (flags.1, flags.2 || bad)), st)
  let run : FlagM C Tsig.Forgery := do
    let coalition ← StateT.lift (corruptCoalition hash D)
    simulateQ (forgerCalls + (operators + topOperators)) (B.main ⟨x.1.publicKey, tv.1, coalition⟩)
  let (((forgery, hit, bound), _), log) ←
    ((run.run (decide (KeyCollision x.2.dealer), false)).run x.2).run
  let win ← Tsig.checkForgery (Tsig.scheme C hash) x.1 x.2 (forgery, log)
  pure (win, hit, bound)

/-- The flag game generates keys and top data before it runs the common continuation. -/
theorem topFlagGameWith_eq {α : Type}
    (makeTop : Tsig.Dealer C → OracleComp (unifSpec + HashSpec) (GenTree × α))
    (answer : α → GenTree → Tsig.SignerState C → (request : TopRequest C) →
      OracleComp (unifSpec + HashSpec) ((TopSessionSpec C request × Bool) × Tsig.SignerState C))
    (B : TopForger HashSpec C) :
    topFlagGameWith hash D makeTop answer B =
      (Tsig.scheme C hash).keyGen >>= fun x => makeTop x.2.dealer >>= flagTail hash D answer B x :=
  rfl

end Form

/-! ## The loop of the opened values with the bottom trees -/

/-- A monadic vector of mapped entries is the map of the monadic vector. -/
private theorem sequenceFin_map {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type} :
    ∀ (n : ℕ) (c : Fin n → m α) (g : Fin n → α → β),
      HashSig.sequenceFin (fun i => g i <$> c i) = (fun f i => g i (f i)) <$> HashSig.sequenceFin c
  | 0, c, g => by
    simp only [HashSig.sequenceFin, map_pure]
    congr 1
    funext i
    exact i.elim0
  | n + 1, c, g => by
    simp only [HashSig.sequenceFin, map_bind, bind_map_left, map_pure]
    refine bind_congr fun head => ?_
    rw [sequenceFin_map n (fun i => c i.succ) (fun i => g i.succ)]
    simp only [bind_map_left]
    refine bind_congr fun tail => ?_
    congr 1
    funext i
    cases i using Fin.cases <;> rfl

/-- `ofFnInOrder` of mapped entries is the map of `ofFnInOrder`. -/
theorem ofFnInOrder_map {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type} (n : ℕ)
    (c : Fin n → m α) (g : Fin n → α → β) :
    ofFnInOrder n (fun i => g i <$> c i) =
      (fun v => Vector.ofFn fun i => g i v[i]) <$> ofFnInOrder n c := by
  rw [HashSig.ofFnInOrder_eq_map_sequenceFin, HashSig.ofFnInOrder_eq_map_sequenceFin, sequenceFin_map,
    Functor.map_map, Functor.map_map]
  congr 1
  funext f
  simp

section Loop

variable {m : Type → Type} [Monad m] (hash : Tsig.Hash C m)

/-- The opened value `F(A_rnd(top, b))` of the dealer and bottom tree `b`. -/
def spareStep (dealer : Tsig.Dealer C) (b : Fin (2 ^ LAYER_HEIGHT)) :
    m (Digest × Option Tsig.BottomTree) := do
  let ρ ← Tsig.F hash dealer.seeds (.randomizer .top (topKey b))
  let tree ← Tsig.bottomTree hash dealer.publicParam dealer.seeds dealer.top b
  pure (ρ, tree)

end Loop

/-- The commitment uses the dealer's opening unless the bottom tree fails and spare commitments
are enabled. -/
def spareOpened (spare : Bool) (spares : Fin (2 ^ LAYER_HEIGHT) → BitVec 128)
    (pairs : Vector (Digest × Option Tsig.BottomTree) (2 ^ LAYER_HEIGHT)) (b : Fin (2 ^ LAYER_HEIGHT)) :
    Digest :=
  if spare && pairs[b].2.isNone then Tsig.lanes2 (spares b) else pairs[b].1

/-- The outputs of the common prefix of the two games of the coupling. -/
abbrev SpareOut (C : Committee) := (Tsig.PublicOutput × Tsig.SignerState C) ×
    (Fin (2 ^ LAYER_HEIGHT) × Fin V → BitVec 128) × (Fin (2 ^ LAYER_HEIGHT) × Fin V → BitVec 128) ×
    (Fin (2 ^ LAYER_HEIGHT) → BitVec 128) × Vector (Digest × Option Tsig.BottomTree) (2 ^ LAYER_HEIGHT)

/-- Some bottom tree of the loop fails. -/
def SpareBad (z : SpareOut C) : Prop := ∃ b : Fin (2 ^ LAYER_HEIGHT), z.2.2.2.2[b].2 = none

section Games

variable (hash : Tsig.Hash C (OracleComp (unifSpec + HashSpec))) (D : Coalition C)

/-- `dealerForgerTop` with the bottom trees computed in the loop for each value of `spare`. -/
def spareTop (spare : Bool) (dealer : Tsig.Dealer C) : OracleComp (unifSpec + HashSpec) GenTree := do
  let first ← liftM ($ᵗ (Fin (2 ^ LAYER_HEIGHT) × Fin V → BitVec 128) : ProbComp _)
  let second ← liftM ($ᵗ (Fin (2 ^ LAYER_HEIGHT) × Fin V → BitVec 128) : ProbComp _)
  let spares ← liftM ($ᵗ (Fin (2 ^ LAYER_HEIGHT) → BitVec 128) : ProbComp _)
  let pairs ← ofFnInOrder (2 ^ LAYER_HEIGHT) (spareStep hash dealer)
  forgerTop hash dealer.publicParam dealer.top first second (spareOpened spare spares pairs)

private theorem dealerForgerTop_true (dealer : Tsig.Dealer C) :
    dealerForgerTop hash true dealer = spareTop hash true dealer := by
  unfold dealerForgerTop spareTop
  refine bind_congr fun first => bind_congr fun second => bind_congr fun spares => ?_
  have hloop : ofFnInOrder (2 ^ LAYER_HEIGHT) (fun b => do
      let ρ ← Tsig.F hash dealer.seeds (.randomizer .top (topKey b))
      if true = true then do
        let tree ← Tsig.bottomTree hash dealer.publicParam dealer.seeds dealer.top b
        pure (if tree.isSome = true then ρ else Tsig.lanes2 (spares b))
      else pure ρ) =
      (fun v => Vector.ofFn fun b => (fun (p : Digest × Option Tsig.BottomTree) =>
        if true && p.2.isNone then Tsig.lanes2 (spares b) else p.1) v[b]) <$>
        ofFnInOrder (2 ^ LAYER_HEIGHT) (spareStep hash dealer) := by
    rw [← ofFnInOrder_map (2 ^ LAYER_HEIGHT) (spareStep hash dealer)
      (fun b (p : Digest × Option Tsig.BottomTree) => if true && p.2.isNone then Tsig.lanes2 (spares b) else p.1)]
    congr 1
    funext b
    simp only [spareStep, ↓reduceIte, map_bind, map_pure]
    refine bind_congr fun ρ => bind_congr fun tree => ?_
    cases tree <;> simp
  rw [hloop, bind_map_left]
  refine bind_congr fun pairs => ?_
  congr 1
  funext b
  simp [spareOpened]

/-- The coupled game builds the bottom trees in order before the forger runs. -/
def spareGame (spare : Bool) (B : TopForger HashSpec C) :
    OracleComp (unifSpec + HashSpec) (Bool × Bool × Bool) :=
  topFlagGameWith hash D
    (fun dealer => do
      let top ← spareTop hash spare dealer
      let pads ← samplePads
      pure (top, pads))
    (fun pads top => topFlagAnswerWith hash D (idealTopPart hash D pads (signatureTarget hash top))
      (dealerSearch hash) top) B

/-- With spare commitments enabled, the rows game equals the game with explicit spare values. -/
theorem rowsFlagGame_true (B : TopForger HashSpec C) :
    rowsFlagGame hash D true B = spareGame hash D true B := by
  simp only [rowsFlagGame, spareGame, dealerForgerTop_true]

/-- Both coupled games start with key generation, the top tree coins and the loop over bottom
trees. -/
def sparePrefix : OracleComp (unifSpec + HashSpec) (SpareOut C) := do
  let x ← (Tsig.scheme C hash).keyGen
  let first ← liftM ($ᵗ (Fin (2 ^ LAYER_HEIGHT) × Fin V → BitVec 128) : ProbComp _)
  let second ← liftM ($ᵗ (Fin (2 ^ LAYER_HEIGHT) × Fin V → BitVec 128) : ProbComp _)
  let spares ← liftM ($ᵗ (Fin (2 ^ LAYER_HEIGHT) → BitVec 128) : ProbComp _)
  let pairs ← ofFnInOrder (2 ^ LAYER_HEIGHT) (spareStep hash x.2.dealer)
  pure (x, first, second, spares, pairs)

private theorem spareGame_eq (spare : Bool) (B : TopForger HashSpec C) :
    anyFlag <$> spareGame hash D spare B = sparePrefix hash >>= fun z => anyFlag <$> (do
      let top ← forgerTop hash z.1.2.dealer.publicParam z.1.2.dealer.top z.2.1 z.2.2.1
        (spareOpened spare z.2.2.2.1 z.2.2.2.2)
      let pads ← samplePads
      flagTail hash D (fun pads top => topFlagAnswerWith hash D
        (idealTopPart hash D pads (signatureTarget hash top)) (dealerSearch hash) top) B z.1 (top, pads)) := by
  simp only [spareGame, topFlagGameWith_eq, spareTop, sparePrefix, bind_assoc, pure_bind, map_bind]

/-- **The coupling of the spare step.** With the bottom trees in the loop, the two games agree
when no bottom tree fails. -/
private theorem accepts_spareGame_le (cache : HashSpec.QueryCache) (B : TopForger HashSpec C) :
    accepts cache (anyFlag <$> spareGame hash D false B) ≤
      accepts cache (anyFlag <$> spareGame hash D true B) +
        (Pr{let z ← runIn (lazyFrom cache) (sparePrefix hash)}[SpareBad z]).toReal := by
  rw [spareGame_eq, spareGame_eq]
  refine accepts_bind_le_add_of_eq cache _ _ _ _ fun z hz => ?_
  have hopened : spareOpened false z.2.2.2.1 z.2.2.2.2 = spareOpened true z.2.2.2.1 z.2.2.2.2 := by
    funext b
    have hb : z.2.2.2.2[b].2 ≠ none := fun h => hz ⟨b, h⟩
    simp only [spareOpened, Bool.false_and, Bool.true_and]
    rw [ite_eq_right_of_eq_false _ _ (by simp),
      ite_eq_right_of_eq_false _ _ (by simpa [Option.isNone_iff_eq_none] using hb)]
  rw [hopened]

end Games

/-! ## The bottom trees in the loop change nothing in the game with no spare value -/

/-- The hash calls with only the hash oracle, whose lift is `Tsig.romHash`. -/
def hashOnly (C : Committee) : Tsig.Hash C (OracleComp HashSpec) :=
  Tsig.Hash.ofBytes (fun input => HashSig.queryLanes input)
    fun input => Hash.Keccak.digestEquiv <$> HashSpec.query (EthLib.Base.listEquivByteArray.symm input)

/-- The random-oracle hash lifts the hash-only operations into the game with coins. -/
theorem romHash_eq_mapHash :
    Tsig.romHash C = Reduction.MapMonad.mapHash (fun x => liftComp x (unifSpec + HashSpec)) (hashOnly C) := by
  unfold hashOnly
  rw [Reduction.MapMonad.mapHash_ofBytes (fun x => liftComp x (unifSpec + HashSpec)) (fun b => liftComp_pure _ b)
    (fun x f => liftComp_bind _ x f)]
  simp only [Tsig.romHash]
  rfl

/-- Two hash computations with the same value for each answer function can replace each other
after a prefix of a game. -/
theorem accepts_interchange {α β : Type} (cache : HashSpec.QueryCache)
    (pre : OracleComp (unifSpec + HashSpec) α) (o₁ o₂ : α → OracleComp HashSpec β)
    (h : ∀ z (f : QueryImpl HashSpec Id), evalWithAnswerFn f (o₁ z) = evalWithAnswerFn f (o₂ z))
    (k : α → β → OracleComp (unifSpec + HashSpec) Bool) :
    accepts cache (pre >>= fun z => liftComp (o₁ z) (unifSpec + HashSpec) >>= k z) =
      accepts cache (pre >>= fun z => liftComp (o₂ z) (unifSpec + HashSpec) >>= k z) := by
  unfold accepts
  rw [runIn_lazyFrom_bind, runIn_lazyFrom_bind]
  congr 1
  refine (evalDistEq_iff_evalDist_eq.mpr (evalDist_bind_congr_of_support _ _ _ fun w _ => ?_)).prEvent_eq _
  have hrun : ∀ (o : OracleComp HashSpec β),
      (simulateQ HashSpec.romImpl (liftComp o (unifSpec + HashSpec) >>= k w.1)).run' w.2 =
        (simulateQ HashSpec.randomOracle o).run w.2 >>= fun v =>
          (simulateQ HashSpec.romImpl (k w.1 v.1)).run v.2 >>= fun u => pure u.1 := by
    intro o
    rw [simulateQ_bind, StateT.run'_eq, StateT.run_bind, OracleSpec.romImpl,
      QueryImpl.simulateQ_add_liftComp_right, map_bind]
    simp only [map_eq_bind_pure_comp, Function.comp_def]
  rw [hrun, hrun]
  exact HashSig.evalDist_interchange_of_le (known := ∅) (o₁ w.1) (o₂ w.1) (fun f _ => h w.1 f) (k w.1)
    (fun _ _ h => by simp at h) pure

/-- The opened values of the dealer alone. -/
private def valuesLoop (dealer : Tsig.Dealer C) : OracleComp HashSpec (Vector Digest (2 ^ LAYER_HEIGHT)) :=
  ofFnInOrder (2 ^ LAYER_HEIGHT) fun b => Tsig.F (hashOnly C) dealer.seeds (.randomizer .top (topKey b))

/-- The opened values of the dealer from the loop with the bottom trees. -/
private def pairsLoop (dealer : Tsig.Dealer C) : OracleComp HashSpec (Vector Digest (2 ^ LAYER_HEIGHT)) :=
  (fun pairs => Vector.ofFn fun b => pairs[b].1) <$> ofFnInOrder (2 ^ LAYER_HEIGHT) (spareStep (hashOnly C) dealer)

/-- The two loops give the same opened values for each answer function. -/
private theorem valuesLoop_agrees (dealer : Tsig.Dealer C) (f : QueryImpl HashSpec Id) :
    evalWithAnswerFn f (valuesLoop dealer) = evalWithAnswerFn f (pairsLoop dealer) := by
  have hpure : ∀ {β : Type} (b : β), (simulateQ f (pure b : OracleComp HashSpec β) : Id β) = pure b :=
    fun b => simulateQ_pure _ b
  have hbind : ∀ {β γ : Type} (x : OracleComp HashSpec β) (g : β → OracleComp HashSpec γ),
      (simulateQ f (x >>= g) : Id γ) = simulateQ f x >>= fun b => simulateQ f (g b) :=
    fun x g => simulateQ_bind _ x g
  unfold valuesLoop pairsLoop evalWithAnswerFn
  rw [simulateQ_map, HashSig.ofFnInOrder_map_monad (fun x => (simulateQ f x : Id _)) hpure hbind,
    HashSig.ofFnInOrder_map_monad (fun x => (simulateQ f x : Id _)) hpure hbind]
  have hrun : ∀ {β : Type} (n : ℕ) (g : Fin n → Id β),
      ofFnInOrder n g = (Vector.ofFn fun i => (g i).run : Id (Vector β n)) :=
    fun n g => HashSig.ofFnInOrder_run n g
  rw [hrun, hrun]
  apply Vector.ext
  intro i hi
  show _ = (Vector.ofFn fun b =>
    (Vector.ofFn fun i => (simulateQ f (spareStep (hashOnly C) dealer i) : Id _).run)[b].1)[i]
  simp only [Vector.getElem_ofFn, spareStep, hbind, hpure, Id.run_bind, Id.run_pure, Fin.getElem_fin]

section NoSpare

variable (D : Coalition C)

/-- `KeyGen` and the coins of the top tree. -/
private def loopPre : OracleComp (unifSpec + HashSpec) ((Tsig.PublicOutput × Tsig.SignerState C) ×
    (Fin (2 ^ LAYER_HEIGHT) × Fin V → BitVec 128) × (Fin (2 ^ LAYER_HEIGHT) × Fin V → BitVec 128) ×
    (Fin (2 ^ LAYER_HEIGHT) → BitVec 128)) := do
  let x ← (Tsig.scheme C (Tsig.romHash C)).keyGen
  let first ← liftM ($ᵗ (Fin (2 ^ LAYER_HEIGHT) × Fin V → BitVec 128) : ProbComp _)
  let second ← liftM ($ᵗ (Fin (2 ^ LAYER_HEIGHT) × Fin V → BitVec 128) : ProbComp _)
  let spares ← liftM ($ᵗ (Fin (2 ^ LAYER_HEIGHT) → BitVec 128) : ProbComp _)
  pure (x, first, second, spares)

/-- The game with flags after the opened values under the commitments. -/
private def loopRest (B : TopForger HashSpec C) (z : (Tsig.PublicOutput × Tsig.SignerState C) ×
    (Fin (2 ^ LAYER_HEIGHT) × Fin V → BitVec 128) × (Fin (2 ^ LAYER_HEIGHT) × Fin V → BitVec 128) ×
    (Fin (2 ^ LAYER_HEIGHT) → BitVec 128)) (opened : Vector Digest (2 ^ LAYER_HEIGHT)) :
    OracleComp (unifSpec + HashSpec) Bool := do
  let top ← forgerTop (Tsig.romHash C) z.1.2.dealer.publicParam z.1.2.dealer.top z.2.1 z.2.2.1 fun b => opened[b]
  let pads ← samplePads
  anyFlag <$> flagTail (Tsig.romHash C) D (fun pads top => topFlagAnswerWith (Tsig.romHash C) D
    (idealTopPart (Tsig.romHash C) D pads (signatureTarget (Tsig.romHash C) top))
    (dealerSearch (Tsig.romHash C)) top) B z.1 (top, pads)

/-- The game with flags with a loop `loop` of the opened values under the commitments. -/
private def loopGame (loop : Tsig.Dealer C → OracleComp HashSpec (Vector Digest (2 ^ LAYER_HEIGHT)))
    (B : TopForger HashSpec C) : OracleComp (unifSpec + HashSpec) Bool :=
  loopPre >>= fun z => liftComp (loop z.1.2.dealer) (unifSpec + HashSpec) >>= loopRest D B z

private theorem rowsFlagGame_false (B : TopForger HashSpec C) :
    anyFlag <$> rowsFlagGame (Tsig.romHash C) D false B = loopGame D valuesLoop B := by
  simp only [rowsFlagGame, topFlagGameWith_eq, dealerForgerTop, loopGame, loopPre, valuesLoop, bind_assoc, pure_bind,
    map_bind, Bool.false_eq_true, ↓reduceIte, bind_pure]
  refine bind_congr fun x => bind_congr fun first => bind_congr fun second => bind_congr fun spares => ?_
  rw [HashSig.ofFnInOrder_map_monad (fun y => liftComp y (unifSpec + HashSpec)) (fun b => liftComp_pure _ b)
    (fun y f => liftComp_bind _ y f)]
  simp only [Reduction.MapMonad.F_map_monad (fun y => liftComp y (unifSpec + HashSpec))
    (fun b => liftComp_pure _ b) (fun y f => liftComp_bind _ y f), ← romHash_eq_mapHash]
  delta loopRest
  rfl

private theorem spareGame_false (B : TopForger HashSpec C) :
    anyFlag <$> spareGame (Tsig.romHash C) D false B = loopGame D pairsLoop B := by
  simp only [spareGame, topFlagGameWith_eq, spareTop, loopGame, loopPre, loopRest, pairsLoop, bind_assoc, pure_bind,
    map_bind, liftComp_map, bind_map_left]
  refine bind_congr fun x => bind_congr fun first => bind_congr fun second => bind_congr fun spares => ?_
  rw [HashSig.ofFnInOrder_map_monad (fun y => liftComp y (unifSpec + HashSpec)) (fun b => liftComp_pure _ b)
    (fun y f => liftComp_bind _ y f)]
  have hstep : ∀ b, liftComp (spareStep (hashOnly C) x.2.dealer b) (unifSpec + HashSpec) =
      spareStep (Tsig.romHash C) x.2.dealer b := by
    intro b
    simp only [spareStep, liftComp_bind, liftComp_pure,
      Reduction.MapMonad.F_map_monad (fun y => liftComp y (unifSpec + HashSpec))
        (fun b => liftComp_pure _ b) (fun y f => liftComp_bind _ y f),
      Reduction.MapMonad.bottomTree_map_monad (fun y => liftComp y (unifSpec + HashSpec))
        (fun b => liftComp_pure _ b) (fun y f => liftComp_bind _ y f), ← romHash_eq_mapHash]
  simp only [hstep]
  refine bind_congr fun pairs => ?_
  congr 2
  funext b
  simp [spareOpened]

/-- The loop of the opened values alone and the loop with the bottom trees give one law. -/
private theorem accepts_rowsFlagGame_false (cache : HashSpec.QueryCache) (B : TopForger HashSpec C) :
    accepts cache (anyFlag <$> rowsFlagGame (Tsig.romHash C) D false B) =
      accepts cache (anyFlag <$> spareGame (Tsig.romHash C) D false B) := by
  rw [rowsFlagGame_false, spareGame_false]
  exact accepts_interchange cache loopPre (fun z => valuesLoop z.1.2.dealer) (fun z => pairsLoop z.1.2.dealer)
    (fun z f => valuesLoop_agrees z.1.2.dealer f) (loopRest D B)

end NoSpare

/-!
## Failed bottom tree searches
-/

/-- **The bottom tree failure bound** sums one top signature search failure bound per bottom
tree after key generation from the fixed hash table. -/
def TopTreesFailRarely (Th : HashInput → HashOutput) : Prop :=
  Pr{let z ← runIn (lazyFrom (baseCache Th)) (sparePrefix (Tsig.romHash C))}[SpareBad z] ≤
    2 ^ LAYER_HEIGHT * Tsig.searchFailure

/-- Converting the signing search failure bound to a real number gives the DKG search failure
bound. -/
theorem searchFailure_toReal : Tsig.searchFailure.toReal = searchFailure := by
  rw [Tsig.searchFailure, searchFailure, ENNReal.toReal_pow, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_pow, ENNReal.toReal_ofNat]

/-- The signing search failure bound is finite. -/
theorem searchFailure_ne_top : Tsig.searchFailure ≠ ⊤ := by
  refine ENNReal.pow_ne_top (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) ?_)
  exact pow_ne_zero _ two_ne_zero

/-- The bottom tree failure bound covers the error from using spare commitments. -/
private theorem topSpareHop_of_trees (Th : HashInput → HashOutput) (trees : TopTreesFailRarely (C := C) Th) :
    TopSpareHop (C := C) Th := by
  intro D B
  have hcouple := accepts_spareGame_le (Tsig.romHash C) D (baseCache Th) B
  rw [← accepts_rowsFlagGame_false, ← rowsFlagGame_true] at hcouple
  refine hcouple.trans (add_le_add le_rfl ?_)
  have hfin : (2 : ℝ≥0∞) ^ LAYER_HEIGHT * Tsig.searchFailure ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) searchFailure_ne_top
  refine (ENNReal.toReal_mono hfin trees).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat, searchFailure_toReal]

/-! ## The failure of one bottom tree -/

open EthLib.Cryptography.Xmss.Internal (cacheTreeWith) in
/-- With a fixed hash and the honest top tree, bottom tree `b` fails only if its top search finds
no codeword. The top check passes by `Tsig.bottomTree_run`, as in `Tsig.searches_of_honestSignature`. -/
private theorem topSearch_eq_none_of_bottomTree (hash : Tsig.Hash C Id) (dealer : Tsig.Dealer C)
    (htop : dealer.top = (Tsig.topTree hash dealer.publicParam dealer.seeds).run) (b : Fin (2 ^ LAYER_HEIGHT))
    (h : (Tsig.bottomTree hash dealer.publicParam dealer.seeds dealer.top b).run = none) :
    (Tsig.topSearch hash dealer b).run = none := by
  by_contra hs
  obtain ⟨found, hfound⟩ := Option.ne_none_iff_exists'.mp hs
  have hrel := Tsig.relatedKey_keyGenFrom hash dealer htop ⟨0, 0, 0, 0⟩
  have hB := Tsig.bottomTree_run hrel b
  have hcache : ((cacheTreeWith hash.lanes (Tsig.dealerPrf hash dealer)
      (Internal.keyGenFrom hash.lanes (Tsig.dealerPrf hash dealer) ⟨0, 0, 0, 0⟩).run.2 b.val).run.top).isOk =
      true := by
    rw [Tsig.topSearch, Id.run_bind, HashSig.ofFnInOrder_run, Id.run_bind, Tsig.treeRoot_bottom hash dealer b _
      (by simp [HashSig.ofFnInOrder_run])] at hfound
    simp only [cacheTreeWith, Internal.signRootWith, Id.run_bind, hrel.publicParam_eq, Tsig.otsSign_dealerPrf]
    rw [← hrel.publicParam_eq] at hfound
    erw [hfound]
    rfl
  revert hB hcache
  cases (cacheTreeWith hash.lanes (Tsig.dealerPrf hash dealer)
    (Internal.keyGenFrom hash.lanes (Tsig.dealerPrf hash dealer) ⟨0, 0, 0, 0⟩).run.2 b.val).run.top with
  | error _ => exact fun _ hc => absurd hc (by simp [Except.isOk, Except.toBool])
  | ok _ =>
    intro hB _
    rw [h] at hB
    simp [Except.toOption] at hB

/-- `spareStep` over the image of a map of monads. -/
theorem spareStep_map_monad {m m' : Type → Type} [Monad m] [Monad m'] [LawfulMonad m] [LawfulMonad m']
    (φ : ∀ {β : Type}, m β → m' β) (map_pure : ∀ {β : Type} (b : β), φ (pure b) = pure b)
    (map_bind : ∀ {β γ : Type} (x : m β) (f : β → m γ), φ (x >>= f) = φ x >>= fun b => φ (f b))
    (hash : Tsig.Hash C m) (dealer : Tsig.Dealer C) (b : Fin (2 ^ LAYER_HEIGHT)) :
    φ (spareStep hash dealer b) = spareStep (Reduction.MapMonad.mapHash φ hash) dealer b := by
  simp only [spareStep, map_bind, map_pure, Reduction.MapMonad.F_map_monad φ map_pure map_bind,
    Reduction.MapMonad.bottomTree_map_monad φ map_pure map_bind]

/-- The loop with the hash of a table is the vector of its values. -/
theorem simulateQ_spareLoop (f : QueryImpl HashSpec Id) (dealer : Tsig.Dealer C) :
    simulateQ (unifFwdAnswerImpl f) (ofFnInOrder (2 ^ LAYER_HEIGHT) (spareStep (Tsig.romHash C) dealer)) =
      pure (Vector.ofFn fun b => (spareStep (Tsig.tableHash C f) dealer b).run) := by
  rw [HashSig.ofFnInOrder_map_monad _ (Tsig.tableSim_pure f) (Tsig.tableSim_bind f)]
  simp only [spareStep_map_monad _ (Tsig.tableSim_pure f) (Tsig.tableSim_bind f), Tsig.mapHash_romHash]
  simp only [← spareStep_map_monad Tsig.idProb Tsig.idProb_pure Tsig.idProb_bind]
  rw [← HashSig.ofFnInOrder_map_monad Tsig.idProb Tsig.idProb_pure Tsig.idProb_bind, Tsig.idProb,
    HashSig.ofFnInOrder_run]

/-- The leaf index of key 0 of bottom tree `b`. -/
private def leafOf (b : Fin (2 ^ LAYER_HEIGHT)) : LeafIndex := UInt32.ofNat (2 ^ LAYER_HEIGHT * b.val)

private theorem treeOf_leafOf (b : Fin (2 ^ LAYER_HEIGHT)) : Tsig.treeOf (leafOf b) = b := by
  have hb := b.isLt
  simp only [LAYER_HEIGHT] at hb
  ext
  simp only [Tsig.treeOf, leafOf, LAYER_HEIGHT, UInt32.toNat_ofNat']
  omega

/-- Bottom tree `b` of the loop fails with probability at most `searchFailure`, from a cache with no
trial input of top key `b`. -/
private theorem prEvent_spareTree_none (cache : HashSpec.QueryCache) (b : Fin (2 ^ LAYER_HEIGHT))
    (hcache : CacheAvoids (IsTopTrialQuery (leafOf b)) cache) :
    Pr{let z ← runIn (lazyFrom cache) (sparePrefix (Tsig.romHash C))}[z.2.2.2.2[b].2 = none] ≤
      Tsig.searchFailure := by
  let K := Tsig.dealerKeyGen (Tsig.romHash C)
  let X := fun dealer : Tsig.Dealer C => (do
    let first ← liftM ($ᵗ (Fin (2 ^ LAYER_HEIGHT) × Fin V → BitVec 128) : ProbComp _)
    let second ← liftM ($ᵗ (Fin (2 ^ LAYER_HEIGHT) × Fin V → BitVec 128) : ProbComp _)
    let spares ← liftM ($ᵗ (Fin (2 ^ LAYER_HEIGHT) → BitVec 128) : ProbComp _)
    let pairs ← ofFnInOrder (2 ^ LAYER_HEIGHT) (spareStep (Tsig.romHash C) dealer)
    pure ((⟨⟨dealer.top.root, dealer.publicParam⟩, dealer.top⟩, ⟨dealer, ∅, fun _ => none, fun _ => none⟩),
      first, second, spares, pairs) : OracleComp (unifSpec + HashSpec) (SpareOut C))
  let S := fun dealer : Tsig.Dealer C => Tsig.topSearch (Tsig.romHash C) dealer b
  have hprefix : runIn (lazyFrom cache) (sparePrefix (Tsig.romHash C)) =
      (simulateQ HashSpec.romImpl (K >>= X)).run' cache := by
    simp only [runIn, lazyFrom, pure_bind, sparePrefix, Tsig.scheme, bind_assoc, K, X]
    rfl
  rw [hprefix]
  -- The top search of tree `b` runs after the prefix, and the event does not read it.
  have hA := Tsig.prEvent_append (K >>= fun d => X d >>= fun z => pure (d, z)) (fun w => S w.1) Prod.snd
    (fun w t => (w, t)) cache (fun z : SpareOut C => z.2.2.2.2[b].2 = none)
    (fun x => x.1.2.2.2.2.2[b].2 = none) fun _ _ => Iff.rfl
  simp only [bind_assoc, pure_bind, map_bind, map_pure, bind_pure] at hA
  rw [← hA]
  -- With one table, a failed tree `b` is a failed top search of `b`.
  refine (prEvent_mono_of_support _ _ (fun x => x.2 = none) fun x hx hP => ?_).trans ?_
  · obtain ⟨f, -, hx⟩ := Tsig.exists_table _ cache hx
    simp only [K, X, S, Tsig.tableSim_bind, Tsig.simulateQ_dealerKeyGen, Tsig.simulateQ_table_liftM_prob,
      simulateQ_spareLoop, Tsig.simulateQ_topSearch, Tsig.tableSim_pure, pure_bind, support_bind, support_pure,
      Set.mem_iUnion, Set.mem_singleton_iff] at hx
    obtain ⟨dealer, hdealer, z, hz, rfl⟩ := hx
    obtain ⟨first, -, second, -, spares, -, rfl⟩ := hz
    exact topSearch_eq_none_of_bottomTree _ dealer (Tsig.top_of_mem_support_dealerKeyGen f hdealer) b
      (by simpa [spareStep] using hP)
  -- The top search moves before the prefix, and the prefix after it is not read.
  have hC := Tsig.prEvent_comm K X S (fun d z t => pure ((d, z), t)) cache (fun x => x.2 = none)
  have hD := Tsig.prEvent_append (K >>= fun d => S d >>= fun t => pure (d, t)) (fun w => X w.1) Prod.snd
    (fun w z => ((w.1, z), w.2)) cache (· = none) (fun x => x.2 = none) fun _ _ => Iff.rfl
  simp only [bind_assoc, pure_bind, map_bind, map_pure, bind_pure] at hC hD
  rw [hC, hD]
  have hS := Tsig.prEvent_topSearch_none (C := C) (leafOf b) cache hcache
  rwa [treeOf_leafOf] at hS

/-! ## The failure of some bottom tree -/

/-- The union bound over a finite set of events. -/
private theorem prEvent_exists_le_sum {α ι : Type} (mx : ProbComp α) (P : ι → α → Prop) (s : Finset ι) :
    Pr{let x ← mx}[∃ i ∈ s, P i x] ≤ ∑ i ∈ s, Pr{let x ← mx}[P i x] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have heq : Pr{let x ← mx}[∃ i ∈ insert a s, P i x] = Pr{let x ← mx}[P a x ∨ ∃ i ∈ s, P i x] := by
      simp only [Finset.mem_insert, exists_eq_or_imp]
    rw [heq]
    exact (prEvent_or_le mx _ _).trans (add_le_add le_rfl ih)

/-- The table of `Th` holds no trial input of a top key. -/
private theorem baseCache_avoids_topTrial (Th : HashInput → HashOutput) (b : Fin (2 ^ LAYER_HEIGHT)) :
    CacheAvoids (IsTopTrialQuery (leafOf b)) (baseCache Th) := by
  rintro x ⟨publicParam, payload, -, rfl⟩
  have hnot := not_baseMpcInput_lanesBytes_thInput publicParam
    (address := Address.msg .top (UInt32.ofNat (EthLib.Cryptography.Xmss.bottomTree (leafOf b))))
    (by simp [Address.tau]) payload
  simp [baseCache, QueryCache.ofFn_apply, hnot]

/-- Each bottom tree runs one top signature search, so the union bound charges `searchFailure`
once per bottom tree. -/
theorem topTreesFailRarely (Th : HashInput → HashOutput) : TopTreesFailRarely (C := C) Th := by
  unfold TopTreesFailRarely SpareBad
  have hsum := prEvent_exists_le_sum (runIn (lazyFrom (baseCache Th)) (sparePrefix (Tsig.romHash C)))
    (fun (b : Fin (2 ^ LAYER_HEIGHT)) (z : SpareOut C) => z.2.2.2.2[b].2 = none) Finset.univ
  simp only [Finset.mem_univ, true_and] at hsum
  refine hsum.trans ((Finset.sum_le_sum fun b _ =>
    prEvent_spareTree_none (baseCache Th) b (baseCache_avoids_topTrial Th b)).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_cast

/-- Replacing the commitment on a failed build costs at most one search failure bound per bottom
tree. -/
theorem topSpareHop (Th : HashInput → HashOutput) : TopSpareHop (C := C) Th :=
  topSpareHop_of_trees Th (topTreesFailRarely Th)

end ThresholdLeanXmss.Dkg.TreeGeneration
