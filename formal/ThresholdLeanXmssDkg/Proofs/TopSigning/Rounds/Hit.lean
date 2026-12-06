module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Rounds.Rounds
public import ThresholdLeanXmssDkg.Proofs.Mpc.HiddenKeys.KeyBadBirthday

/-!
# Probability of a hidden key hit

As in Game 1 of PRAWNS Theorem 5.1, the bound separates a collision among dealer keys from a
query at a hidden key.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal
open EthLib.Cryptography.SufCma (runIn)

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee}

/-- A simulation commutes with a map of its state that each step commutes with. -/
private theorem run_simulateQ_shift {ι : Type} {spec : OracleSpec ι} {m : Type → Type}
    [Monad m] [LawfulMonad m] {σ : Type} (impl : QueryImpl spec (StateT σ m)) (shift : σ → σ)
    (h : ∀ t s, (impl t).run (shift s) = Prod.map id shift <$> (impl t).run s) {α : Type}
    (oa : OracleComp spec α) (s : σ) :
    (simulateQ impl oa).run (shift s) = Prod.map id shift <$> (simulateQ impl oa).run s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x => simp
  | query_bind t oa ih =>
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, StateT.run_bind, map_bind]
      rw [h t s, bind_map_left]
      exact bind_congr fun x => ih x.1 x.2

section KeyCollision

/-- The seeds and the pair keys have a repeat. -/
private def keysRepeat (v : (C.Term → Seed) × (C.Pair → Seed)) : Prop :=
  ¬ (C.terms.map v.1 ++ (Finset.univ : Finset C.Pair).toList.map v.2).Nodup

/-- The seeds and the pair keys of the dealer. -/
private def sampleKeys : ProbComp ((C.Term → Seed) × (C.Pair → Seed)) := do
  let seeds ← sampleSeeds (C := C)
  let pairKeys ← samplePairKeys (C := C)
  pure (seeds, pairKeys)

/-- The birthday bound on the seeds and the pair keys. -/
private theorem prEvent_keysRepeat_le :
    Pr{let v ← sampleKeys (C := C)}[keysRepeat v] ≤
      ((hiddenNames (C := C)).length.choose 2 : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  refine le_of_eq_of_le ?_ prEvent_not_nodup_privVal_le
  have hmap : (fun priv : SeedPriv C => (priv.term, priv.pair)) <$> samplePriv (C := C) =
      ((fun s i j => Tsig.lanes4 (s i j)) <$> ($ᵗ (C.Party → C.Party → BitVec 256))) >>= fun _ =>
        sampleKeys (C := C) := by
    simp only [samplePriv, sampleKeys, map_bind, map_pure]
  have hev : ∀ priv : SeedPriv C, keysRepeat (priv.term, priv.pair) ↔
      ¬ ((hiddenNames (C := C)).map (privVal priv)).Nodup := fun priv => by
    simp only [keysRepeat, hiddenNames, List.map_append, List.map_map]
    rfl
  calc Pr{let v ← sampleKeys (C := C)}[keysRepeat v]
      = Pr{let v ← (fun priv : SeedPriv C => (priv.term, priv.pair)) <$> samplePriv (C := C)}[keysRepeat v] := by
        rw [hmap, (EvalDistEq.bind_const _ _).prEvent_eq]
    _ = _ := by
        rw [prEvent_map]
        simp only [hev]

/-- A key collision of `KeyGen` is a repeat of the sampled seeds and pair keys. -/
private theorem prEvent_keyCollision_dealerKeyGen_le (cache : HashSpec.QueryCache) :
    Pr{let d ← (simulateQ HashSpec.romImpl (Tsig.dealerKeyGen (Tsig.romHash C))).run' cache}[KeyCollision d] ≤
      Pr{let v ← sampleKeys (C := C)}[keysRepeat v] := by
  let coins : ProbComp (BitVec 128 × (C.Term → BitVec 256) × (C.Pair → BitVec 256)) := do
    let pp ← $ᵗ BitVec 128
    let seeds ← $ᵗ (C.Term → BitVec 256)
    let pairKeys ← $ᵗ (C.Pair → BitVec 256)
    pure (pp, seeds, pairKeys)
  let rest := fun w : BitVec 128 × (C.Term → BitVec 256) × (C.Pair → BitVec 256) =>
    (simulateQ HashSpec.romImpl (do
      let top ← Tsig.topTree (Tsig.romHash C) (Tsig.lanes2 w.1) fun T => Tsig.lanes4 (w.2.1 T)
      pure (⟨Tsig.lanes2 w.1, fun T => Tsig.lanes4 (w.2.1 T), fun p => Tsig.lanes4 (w.2.2 p), top⟩ :
        Tsig.Dealer C))).run' cache
  have hrun : (simulateQ HashSpec.romImpl (Tsig.dealerKeyGen (Tsig.romHash C))).run' cache = coins >>= rest := by
    simp only [Tsig.dealerKeyGen, run'_simulateQ_romImpl_bind, roSim.run_liftM, bind_map_left, coins, rest,
      bind_assoc, pure_bind]
  rw [hrun]
  refine (prEvent_bind_le_prEvent_add_of_support coins rest
    (fun w => keysRepeat ((fun T => Tsig.lanes4 (w.2.1 T)), fun p => Tsig.lanes4 (w.2.2 p))) KeyCollision
    (ε := 0) fun w _ hw => le_of_eq ((prEvent_eq_zero_iff _ _).2 fun d hd hkc => hw ?_)).trans (le_of_eq ?_)
  · obtain ⟨top, -, htop⟩ := (mem_support_bind_iff _ _ _).1 (support_simulateQ_run'_subset _ _ _ hd)
    rw [support_pure, Set.mem_singleton_iff] at htop
    subst htop
    exact hkc
  · have hmap : (fun w : BitVec 128 × (C.Term → BitVec 256) × (C.Pair → BitVec 256) =>
        ((fun T => Tsig.lanes4 (w.2.1 T)), fun p => Tsig.lanes4 (w.2.2 p))) <$> coins =
        ($ᵗ BitVec 128 : ProbComp _) >>= fun _ => sampleKeys (C := C) := by
      simp only [coins, sampleKeys, sampleSeeds, samplePairKeys, map_bind, map_pure, bind_map_left]
    rw [add_zero, ← (EvalDistEq.bind_const ($ᵗ BitVec 128 : ProbComp _) (sampleKeys (C := C))).prEvent_eq,
      ← hmap, prEvent_map]

end KeyCollision

section Hit

variable (hash : Tsig.Hash C (OracleComp (unifSpec + HashSpec))) (D : Coalition C)

/-- The run of the forger in `topFlagGameWith` with the hit flag from `false`, and its hit flag. -/
def hitRunWith {α : Type}
    (makeTop : Tsig.Dealer C → OracleComp (unifSpec + HashSpec) (GenTree × α))
    (answer : α → GenTree → Tsig.SignerState C → (request : TopRequest C) →
      OracleComp (unifSpec + HashSpec) ((TopSessionSpec C request × Bool) × Tsig.SignerState C))
    (B : TopForger HashSpec C) (out : Tsig.PublicOutput) (st : Tsig.SignerState C) :
    OracleComp (unifSpec + HashSpec) Bool := do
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
  let (((forgery, hit, _), _), log) ← ((run.run (false, false)).run st).run
  let _ ← Tsig.checkForgery (Tsig.scheme C hash) out st (forgery, log)
  pure hit

/-- `topFlagGameWith` with the key collision of the dealer and the hit flag from `false`. -/
def hitGameWith {α : Type}
    (makeTop : Tsig.Dealer C → OracleComp (unifSpec + HashSpec) (GenTree × α))
    (answer : α → GenTree → Tsig.SignerState C → (request : TopRequest C) →
      OracleComp (unifSpec + HashSpec) ((TopSessionSpec C request × Bool) × Tsig.SignerState C))
    (B : TopForger HashSpec C) : OracleComp (unifSpec + HashSpec) (Bool × Bool) := do
  let (out, st) ← (Tsig.scheme C hash).keyGen
  let hit ← hitRunWith hash D makeTop answer B out st
  pure (decide (KeyCollision st.dealer), hit)

/-- The hit flag of `topFlagGameWith` is the key collision or the flag of the hidden calls. -/
private theorem hit_topFlagGameWith {α : Type}
    (makeTop : Tsig.Dealer C → OracleComp (unifSpec + HashSpec) (GenTree × α))
    (answer : α → GenTree → Tsig.SignerState C → (request : TopRequest C) →
      OracleComp (unifSpec + HashSpec) ((TopSessionSpec C request × Bool) × Tsig.SignerState C))
    (B : TopForger HashSpec C) :
    (·.2.1) <$> topFlagGameWith hash D makeTop answer B =
      (fun z => z.1 || z.2) <$> hitGameWith hash D makeTop answer B := by
  unfold topFlagGameWith hitGameWith hitRunWith
  simp only [map_bind, bind_assoc]
  refine bind_congr fun outSt => ?_
  obtain ⟨out, st⟩ := outSt
  dsimp only
  refine bind_congr fun topValues => ?_
  obtain ⟨top, values⟩ := topValues
  dsimp only
  let forgerCalls : QueryImpl (unifSpec + HashSpec) (FlagM C) := fun t =>
    StateT.mk fun flags => (·, (flags.1 || decide (IsHiddenCall D st.dealer t), flags.2)) <$>
      QueryImpl.ofLift (unifSpec + HashSpec) (GameM HashSpec C) t
  let operators : QueryImpl (Tsig.OperatorSpec C) (FlagM C) := fun request =>
    StateT.lift (staticOperators hash request)
  let topOperators : QueryImpl (TopSessionSpec C) (FlagM C) := fun request =>
    StateT.mk fun flags => StateT.mk fun st => do
      let ((value, bad), st) ← liftM (answer values top st request)
      pure ((value, (flags.1, flags.2 || bad)), st)
  let impl := forgerCalls + (operators + topOperators)
  let shift : Bool × Bool → Bool × Bool := fun f => (decide (KeyCollision st.dealer) || f.1, f.2)
  have hstep : ∀ t s, (impl t).run (shift s) = Prod.map id shift <$> (impl t).run s := by
    rintro (t | (request | request)) s
    · simp [impl, forgerCalls, shift, Bool.or_assoc]
    · simp [impl, operators, shift]
    · simp only [impl, topOperators, shift, QueryImpl.add_apply_inr]
      refine StateT.ext fun st' => ?_
      simp only [StateT.run_map, StateT.run_mk, map_bind, map_pure]
      rfl
  have hrun : ∀ s, (do
        let coalition ← StateT.lift (corruptCoalition hash D)
        simulateQ impl (B.main ⟨out.publicKey, top, coalition⟩) : FlagM C Tsig.Forgery).run (shift s) =
      Prod.map id shift <$> (do
        let coalition ← StateT.lift (corruptCoalition hash D)
        simulateQ impl (B.main ⟨out.publicKey, top, coalition⟩) : FlagM C Tsig.Forgery).run s := by
    intro s
    simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, map_bind]
    exact bind_congr fun c => run_simulateQ_shift impl shift hstep _ s
  have h0 := hrun (false, false)
  simp only [shift, Bool.or_false] at h0
  simp only [impl, forgerCalls, operators, topOperators] at h0
  rw [h0]
  simp only [StateT.run_map, WriterT.run_map', bind_map_left, map_pure]
  refine bind_congr fun a => bind_congr fun _ => ?_
  simp only [pure_bind]
  rfl

/-- The key collision of a hit game has the birthday bound. -/
private theorem prEvent_hitGameWith_keyCollision_le (cache : HashSpec.QueryCache) {α : Type}
    (makeTop : Tsig.Dealer C → OracleComp (unifSpec + HashSpec) (GenTree × α))
    (answer : α → GenTree → Tsig.SignerState C → (request : TopRequest C) →
      OracleComp (unifSpec + HashSpec) ((TopSessionSpec C request × Bool) × Tsig.SignerState C))
    (B : TopForger HashSpec C) :
    Pr{let z ← runIn (lazyFrom cache) (hitGameWith (Tsig.romHash C) D makeTop answer B)}[z.1 = true] ≤
      Pr{let v ← sampleKeys (C := C)}[keysRepeat v] := by
  let K := Tsig.dealerKeyGen (Tsig.romHash C)
  let R := fun dealer : Tsig.Dealer C => hitRunWith (Tsig.romHash C) D makeTop answer B
    ⟨⟨dealer.top.root, dealer.publicParam⟩, dealer.top⟩ ⟨dealer, ∅, fun _ => none, fun _ => none⟩
  have hgame : runIn (lazyFrom cache) (hitGameWith (Tsig.romHash C) D makeTop answer B) =
      (simulateQ HashSpec.romImpl (K >>= fun d => R d >>= fun hit =>
        pure (decide (KeyCollision d), hit))).run' cache := by
    simp only [runIn, lazyFrom, pure_bind, hitGameWith, Tsig.scheme, bind_assoc, K, R]
    rfl
  have hA := Tsig.prEvent_append K R id (fun d hit => (decide (KeyCollision d), hit)) cache KeyCollision
    (fun z : Bool × Bool => z.1 = true) fun d _ => decide_eq_true_iff
  rw [hgame, hA, id_map]
  exact prEvent_keyCollision_dealerKeyGen_le cache

end Hit

/-- The hit flag records a dealer key collision or a forger query at a hidden input. -/
def rowsHitGame (hash : Tsig.Hash C (OracleComp (unifSpec + HashSpec))) (D : Coalition C)
    (spare : Bool) (B : TopForger HashSpec C) : OracleComp (unifSpec + HashSpec) (Bool × Bool) :=
  hitGameWith hash D
    (fun dealer => do
      let top ← dealerForgerTop hash spare dealer
      let pads ← samplePads
      pure (top, pads))
    (fun pads top => topFlagAnswerWith hash D (idealTopPart hash D pads (signatureTarget hash top))
      (dealerSearch hash) top) B

private theorem hit_rowsFlagGame (hash : Tsig.Hash C (OracleComp (unifSpec + HashSpec))) (D : Coalition C)
    (spare : Bool) (B : TopForger HashSpec C) :
    (·.2.1) <$> rowsFlagGame hash D spare B = (fun z => z.1 || z.2) <$> rowsHitGame hash D spare B :=
  hit_topFlagGameWith hash D _ _ B

section Steps

variable (Th : HashInput → HashOutput)

/-- **The hidden query bound** sums the chance of guessing a term seed or honest pair key over
the forger's byte queries in collision-free runs. This is event E2 in Game 1 of the proof of
PRAWNS Theorem 5.1. -/
def TopHiddenCallBound : Prop :=
  ∀ (D : Coalition C) (B : TopForger HashSpec C) (q : ℕ),
    (∀ out, IsQueryBoundP (B.main out) (IsTopForgerHash HashSpec C) q) →
      Pr{let z ← runIn (lazyFrom (baseCache Th)) (rowsHitGame (Tsig.romHash C) D true B)}[
          z.1 = false ∧ z.2 = true] ≤
        ((q * (termCount C + C.n ^ 2) : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹

/-- The count of the seeds and of the pair keys. -/
theorem length_hiddenNames_le_keys : (hiddenNames (C := C)).length ≤ termCount C + C.n ^ 2 := by
  have lenT : C.terms.length = termCount C := by simp [Committee.terms, termCount]
  have lenP : (Finset.univ : Finset C.Pair).toList.length ≤ C.n ^ 2 := by
    rw [Finset.length_toList, Finset.card_univ]
    refine card_pair_le.trans ?_
    rw [Nat.choose_two_right, pow_two]
    exact Nat.div_le_self _ _ |>.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  simp only [hiddenNames, List.length_append, List.length_map, lenT]
  omega

/-- The birthday count is at most the square of the key count. -/
private theorem choose_hiddenNames_le : (hiddenNames (C := C)).length.choose 2 ≤ (termCount C + C.n ^ 2) ^ 2 := by
  have h := two_mul_choose_two_add (hiddenNames (C := C)).length
  have hl := length_hiddenNames_le_keys (C := C)
  rw [pow_two]
  nlinarith

/-- The union bound on a disjunction, split at the first flag. -/
private theorem prEvent_or_split_le (mx : ProbComp (Bool × Bool)) :
    Pr{let z ← mx}[(z.1 || z.2) = true] ≤
      Pr{let z ← mx}[z.1 = true] + Pr{let z ← mx}[z.1 = false ∧ z.2 = true] := by
  refine (prEvent_mono _ _ (fun z => z.1 = true ∨ (z.1 = false ∧ z.2 = true)) fun z h => ?_).trans
    (prEvent_or_le _ _ _)
  cases hz : z.1 <;> simp_all

/-- The dealer collision bound and the forger's hidden query bound together cover the hit flag.
-/
theorem topHitBound_of_calls (calls : TopHiddenCallBound (C := C) Th) : TopHitBound (C := C) Th := by
  intro D B q hq
  rw [hit_rowsFlagGame, accepts_map_eq]
  have hkc : Pr{let z ← runIn (lazyFrom (baseCache Th)) (rowsHitGame (Tsig.romHash C) D true B)}[z.1 = true] ≤
      ((hiddenNames (C := C)).length.choose 2 : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ :=
    (prEvent_hitGameWith_keyCollision_le D (baseCache Th) _ _ B).trans (prEvent_keysRepeat_le (C := C))
  have hsum := (prEvent_or_split_le _).trans (add_le_add hkc (calls D B q hq))
  have harith : ((hiddenNames (C := C)).length.choose 2 : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ +
      ((q * (termCount C + C.n ^ 2) : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ ≤
      ((q * (termCount C + C.n ^ 2) + (termCount C + C.n ^ 2) ^ 2 : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
    rw [add_comm (q * _), Nat.cast_add, add_mul]
    gcongr
    exact_mod_cast choose_hiddenNames_le (C := C)
  have hne : ((q * (termCount C + C.n ^ 2) + (termCount C + C.n ^ 2) ^ 2 : ℕ) : ℝ≥0∞) *
      (2 ^ 256 : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.inv_ne_top.2 (by positivity))
  refine (ENNReal.toReal_mono hne (hsum.trans harith)).trans (le_of_eq ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat, div_eq_mul_inv]

end Steps

end ThresholdLeanXmss.Dkg.TreeGeneration
