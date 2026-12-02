module

public import ThresholdLeanXmss.Proofs.Correctness.Support
public import ThresholdLeanXmssTest.Correctness.BadScheme

/-!
# Two more tests of `SigningCorrectness`

- The operators `refuseAnswer` refuse round 2. A quorum of them outputs no signature with
  probability one, so they break the bound of `failsRarely` (`not_failsRarely_refuse`). `SignsCorrectly`
  holds for them, since they give no signature to check.
- One operator of `wrongShareAnswer` sends a wrong part in round 2. Under the hash `idHash`, the end
  check of the quorum gives `.error ()`, so `SignsCorrectly` fails for it (`not_signsCorrectly_wrongShare`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Tsig.Test

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open EthLib.Cryptography.SufCma (runIn)

/-! ## The operators that refuse round 2 -/

/-- The operators of `answer`, except that each refuses round 2. -/
def refuseAnswer {m : Type → Type} [Monad m] (hash : Hash one m) (st : SignerState one) :
    (request : Request one) → m (OperatorSpec one request × SignerState one)
  | .round2 .. => pure (none, st)
  | request => answer hash st request

/-- Threshold leanXMSS with the operators `refuseAnswer`. -/
def refuseScheme (hash : Hash one (OracleComp (unifSpec + HashSpec))) : Scheme HashSpec one (SignerState one) :=
  { scheme one hash with answer := refuseAnswer hash }

theorem support_bind_subset {α β : Type} {x : OracleComp (unifSpec + HashSpec) α}
    {f : α → OracleComp (unifSpec + HashSpec) β} {S : Set β} (h : ∀ a ∈ support x, support (f a) ⊆ S) :
    support (x >>= f) ⊆ S := by
  rw [support_bind]
  exact Set.iUnion₂_subset h

/-- A quorum of the operators `refuseAnswer` outputs no signature. -/
theorem quorumRun_refuse (hash : Hash one (OracleComp (unifSpec + HashSpec))) (publicParam : PublicParam)
    (sk : SignerState one) (leafIndex : LeafIndex) (message : Message) :
    support (quorumRun hash (refuseAnswer hash) publicParam sk J₀ leafIndex message) ⊆ {.ok none} := by
  have hsigners : one.parties.filter (· ∈ J₀.1) = [⟨0, by decide⟩] := by decide
  unfold quorumRun
  rw [hsigners]
  refine support_bind_subset fun ⟨tree, sk⟩ _ => ?_
  rcases tree with _ | ⟨tree, _⟩
  · simp
  refine support_bind_subset fun ⟨round1, sk⟩ _ => ?_
  rcases round1 with _ | round1
  · simp
  refine support_bind_subset fun found _ => ?_
  rcases found with _ | ⟨randomizer, x⟩
  · simp
  have hcollect : ∀ sk, collect (Vector.replicate V none)
      (fun i sk => refuseAnswer hash sk (.round2 i J₀ leafIndex message round1)) [⟨0, by decide⟩] sk =
        pure (none, sk) := fun _ => rfl
  dsimp only
  rw [hcollect, pure_bind]
  simp

/-- The bound of `failsRarely` is below one. -/
theorem signingFailureBound_lt_one : signingFailureBound < 1 := by
  have hs : (((2 ^ 128 - CODE_SIZE : ℕ) : ℝ≥0∞) / 2 ^ 128) ^ MAX_RANDOMIZER_TRIALS ≤
      ENNReal.ofReal (Real.exp (-4000)) := by
    rw [HashSig.ofReal_one_sub_div _ _ (by simp [CODE_SIZE]), ← ENNReal.ofReal_pow (by norm_num [CODE_SIZE])]
    exact ENNReal.ofReal_le_ofReal all_trials_fail_probability
  have hexp : Real.exp (-4000) < 1 / 2 := by
    have h2 : (2 : ℝ) < Real.exp 4000 := by
      have := Real.add_one_lt_exp (by norm_num : (4000 : ℝ) ≠ 0)
      linarith
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) h2
  calc signingFailureBound ≤ 2 * ENNReal.ofReal (Real.exp (-4000)) := mul_le_mul_right hs 2
    _ = ENNReal.ofReal (2 * Real.exp (-4000)) := by rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    _ < 1 := ENNReal.ofReal_lt_one.mpr (by linarith)

/-- The operators that refuse round 2 break `failsRarely`. From the empty cache, their quorum
outputs no signature with probability one. -/
theorem not_failsRarely_refuse :
    ¬ ∀ cache : HashSpec.QueryCache, CacheAvoids (IsTopTrialQuery 0) cache → CacheAvoids (IsBottomTrialQuery 0) cache →
      Pr{let z ← runIn (romFrom cache) (honestRun (refuseScheme (romHash one)) (romHash one) J₀ 0 message₀)}[z = none]
        ≤ signingFailureBound := by
  intro h
  let run := honestRun (refuseScheme (romHash one)) (romHash one) J₀ 0 message₀
  have hone : Pr{let z ← runIn (romFrom ∅) run}[z = none] = 1 := by
    refine (prEvent_eq_one_iff _ _).2 fun z hz => ?_
    rw [runIn_romFrom, StateT.run'_eq, support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    have hsupp : support run ⊆ {none} := by
      refine support_bind_subset fun _ _ => support_bind_subset fun r hr => ?_
      rw [quorumRun_refuse _ _ _ _ _ hr]
      simp
    exact hsupp (EthLib.Cryptography.fst_mem_support_of_mem_support_run_romImpl hy)
  have := h ∅ (fun _ _ => rfl) (fun _ _ => rfl)
  rw [hone] at this
  exact absurd this (not_le.mpr signingFailureBound_lt_one)

/-! ## A wrong part in round 2 -/

attribute [local instance] digestAdd digestZero digestAddCommMonoid

/-- A codeword that a search finds has a digit below the chain end, since its digits sum to
`T = 106 < 3 · 58`. -/
theorem exists_lt_of_signCodeword {C : Committee} {hash : Hash C Id} {publicParam : PublicParam} {c : Digest}
    {e : UInt32} {message : Message} {ρ : Digest} {randomizer : Randomizer} {x : Vector (Fin CHAIN_LENGTH) V}
    (h : (signCodeword hash publicParam c e message ρ).run = some (randomizer, x)) :
    ∃ l : Fin V, x[l].val < CHAIN_LENGTH - 1 := by
  rw [signCodeword, Id.run_bind] at h
  split at h
  · exact absurd h (by simp)
  · rw [Id.run_bind, Internal.findCodeword_eq] at h
    obtain ⟨j, -, -, -, htest, -⟩ := Wots.findFirst_spec h
    rw [Id.run_map] at htest
    have hsum := (codeword?_eq_some htest).2.2
    by_contra hall
    simp only [not_exists, not_lt] at hall
    have hx : x = Vector.replicate V ⟨3, by decide⟩ := Vector.ext fun l hl => Fin.ext (by
      have h1 : CHAIN_LENGTH - 1 ≤ (x[l]'hl).val := hall ⟨l, hl⟩
      have h2 : (x[l]'hl).val < CHAIN_LENGTH := (x[l]'hl).isLt
      rw [Vector.getElem_replicate]
      have h4 : CHAIN_LENGTH = 4 := rfl
      show (x[l]'hl).val = 3
      omega)
    rw [hx] at hsum
    exact absurd hsum (by decide)

/-- A hash that keeps the value of each input of 8 lanes, namely its lanes 4 and 5, and gives `good`
on each other input. A chain step and a commitment have 8 lanes, so a chain step keeps its value and
a commitment is its randomizer value. -/
def idHash : Hash one Id where
  lanes input := if input.size = 8 then ⟨input[4]!, input[5]!, 0, 0⟩ else good
  prf _ _ := ⟨0, 0⟩
  mask _ _ _ _ := ⟨0, 0⟩

/-- Under `idHash`, each part of `Eval'` is zero. -/
theorem eval_idHash (keys : Keys one) (i : one.Party) (J : one.Quorum) (x : Point) (message : Message) :
    (eval idHash keys i J x message).run = 0 := by
  rw [eval_run]
  simp [idHash, zero_eq, Id.run]

/-- Under `idHash`, a walk keeps its value. -/
theorem chain_idHash (publicParam : PublicParam) (layer : Layer) (e : UInt32) (i : Fin V) (start steps : ℕ)
    (h : start + steps < CHAIN_LENGTH) (value : Digest) :
    (chain idHash.lanes publicParam layer e i start steps h value).run = value := by
  induction steps with
  | zero => rfl
  | succ s ih =>
    rw [chain_succ, Id.run_bind, ih]
    simp [chainStep, th, idHash, thInput, halfOf]
    rfl

/-- Under `idHash`, the zero value opens the zero commitment and the first trial is a codeword. -/
theorem signCodeword_idHash (publicParam : PublicParam) (e : UInt32) :
    (signCodeword idHash publicParam ⟨0, 0⟩ e message₀ ⟨0, 0⟩).isSome = true := by
  obtain ⟨n, hn⟩ : ∃ n, MAX_RANDOMIZER_TRIALS = n + 1 := ⟨2 ^ 32 - 1, rfl⟩
  simp only [signCodeword, commitment, Internal.findCodeword, hashTrials, hn, Wots.findFirst, idHash]
  obtain ⟨xg, hxg⟩ := Option.isSome_iff_exists.mp codeword_good
  simp [thInput, Hash.Keccak.Lanes2.toArray, Hash.Keccak.Lanes4.toArray, message₀]
  dsimp only [bind, pure]
  simp only [halfOf, good, Fin.val_zero, ↓reduceIte] at hxg
  simp [good, hxg]

/-- The rows of `zeroTree`. -/
def zeroRows : Vector (Digest × Digest × Digest) V := Vector.replicate V (⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩)

/-- A bottom tree with zero rows and zero commitments. -/
def zeroTree : BottomTree :=
  ⟨Vector.replicate _ zeroRows, Vector.replicate _ ⟨0, 0⟩, ⟨0, 0⟩,
    ⟨⟨0, 0⟩, Vector.replicate V ⟨0, 0⟩, Vector.replicate LAYER_HEIGHT ⟨0, 0⟩⟩⟩

/-- A part of round 2 with each opened value replaced by `⟨1, 0⟩`. -/
def wrongParts (values : Vector (Option Digest) V) : Vector (Option Digest) V :=
  values.map (Option.map fun _ => ⟨1, 0⟩)

/-- The operators of `answer`, except that a tree request returns `zeroTree` and that each opened
value of round 2 is `⟨1, 0⟩`. -/
def wrongShareAnswer (hash : Hash one Id) (st : SignerState one) :
    (request : Request one) → Id (OperatorSpec one request × SignerState one)
  | .tree b => pure (some (zeroTree, ⟨0, 0⟩), { st with trees := Function.update st.trees b (some (some zeroTree)) })
  | .round2 i J e message parts =>
      pure (((answer hash st (.round2 i J e message parts)).run.1.map wrongParts : Option _),
        (answer hash st (.round2 i J e message parts)).run.2)
  | request => answer hash st request

/-- The quorum of the operators `wrongShareAnswer` gives `.error ()`. -/
theorem quorumRun_wrongShare :
    (quorumRun idHash (wrongShareAnswer idHash) dealer₀.publicParam (initialState dealer₀) J₀ 0 message₀).run =
      .error () := by
  have hans : wrongShareAnswer idHash (initialState dealer₀) (.tree (treeOf 0)) =
      (some (zeroTree, ⟨0, 0⟩), ⟨dealer₀, ∅, fun _ => none,
        Function.update (fun _ => none) (treeOf 0) (some (some zeroTree))⟩) := rfl
  have hc : zeroTree.commitments[keyOf 0] = ⟨0, 0⟩ := by simp [zeroTree]
  have hrows : zeroTree.cpk[keyOf 0] = zeroRows := by simp [zeroTree]
  unfold quorumRun
  rw [Id.run_bind, hans]
  dsimp only [Id.run, bind]
  have hsigners : one.parties.filter (· ∈ J₀.1) = [⟨0, by decide⟩] := by decide
  let Q : SignerState one → Prop := fun s =>
    s.dealer = dealer₀ ∧ s.corrupt = ∅ ∧ s.trees (treeOf 0) = some (some zeroTree)
  let Inv₁ : SignerState one → Prop := fun s => Q s ∧ (s.bound 0 = none ∨ s.bound 0 = some message₀)
  let Inv₂ : SignerState one → Prop := fun s => Q s ∧ s.bound 0 = some message₀
  let round1 := fun i => (eval idHash (dealer₀.keys i) i J₀ (.randomizer .bottom 0) message₀).run
  have hround1 : ∀ i ∈ one.parties.filter (· ∈ J₀.1), ∀ s, Inv₁ s →
      (wrongShareAnswer idHash s (.round1 i J₀ 0 message₀)).run.1 = some (round1 i) ∧
        Inv₂ (wrongShareAnswer idHash s (.round1 i J₀ 0 message₀)).run.2 := by
    rintro i - s ⟨⟨hd, hcor, ht⟩, hb⟩
    have hcond : ¬(i ∈ s.corrupt ∨ i ∉ J₀.1 ∨ (s.bound 0).any (· ≠ message₀) = true) := by
      rcases hb with hb | hb <;> simp [hcor, J₀, hb]
    rw [show wrongShareAnswer idHash s (.round1 i J₀ 0 message₀) = answer idHash s (.round1 i J₀ 0 message₀)
      from rfl]
    simp only [answer, hcond, ↓reduceIte]
    exact ⟨by rw [hd]; rfl, ⟨hd, hcor, ht⟩, by simp⟩
  obtain ⟨p₁, hp₁, hpost₁, hpg₁⟩ := collect_run (⟨0, 0⟩ : Digest)
    (fun i sk => wrongShareAnswer idHash sk (.round1 i J₀ 0 message₀)) round1 Inv₁ Inv₂
    (fun s h => ⟨h.1, Or.inr h.2⟩) _ hround1
    ⟨dealer₀, ∅, fun _ => none, Function.update (fun _ => none) (treeOf 0) (some (some zeroTree))⟩
    ⟨⟨rfl, rfl, by simp⟩, Or.inl rfl⟩
  have hpost₁ := hpost₁ (by rw [hsigners]; exact List.cons_ne_nil _ _)
  generalize collect (⟨0, 0⟩ : Digest) (fun i sk => wrongShareAnswer idHash sk (.round1 i J₀ 0 message₀))
    (one.parties.filter (· ∈ J₀.1))
    ⟨dealer₀, ∅, fun _ => none, Function.update (fun _ => none) (treeOf 0) (some (some zeroTree))⟩ = R₁
    at hp₁ hpost₁ ⊢
  obtain ⟨r₁, s₂⟩ := R₁
  dsimp only [Id.run] at hp₁ hpost₁ ⊢
  subst hp₁
  have hzero : ∀ parts : one.Party → Digest, (∀ j ∈ J₀.1, parts j = round1 j) → combine J₀ parts = ⟨0, 0⟩ :=
    fun parts h => by
      rw [combine_eq, Finset.sum_congr rfl fun j hj => (h j hj).trans (eval_idHash _ _ _ _ _)]
      exact Finset.sum_const_zero
  have hparty : ∀ j : one.Party, j = ⟨0, by decide⟩ := by decide
  have hp₁ : ∀ j ∈ J₀.1, p₁ j = round1 j := fun j _ => hpg₁ j (by
    rw [hsigners, hparty j]
    exact List.mem_singleton_self _)
  obtain ⟨⟨randomizer, x⟩, hsc⟩ := Option.isSome_iff_exists.mp (signCodeword_idHash dealer₀.publicParam 0)
  dsimp only
  rw [hzero p₁ hp₁, hc, hsc]
  dsimp only
  let round2 := fun (i : one.Party) => wrongParts (Vector.ofFn fun l => if x[l].val < CHAIN_LENGTH - 1 then
    some (eval idHash (dealer₀.keys i) i J₀ (.chain .bottom 0 l x[l]) message₀).run else none)
  have hsc' : ∀ parts : one.Party → Digest, (∀ j ∈ J₀.1, parts j = round1 j) →
      signCodeword idHash (dealer₀.keys ⟨0, by decide⟩).publicParam ⟨0, 0⟩ 0 message₀ (combine J₀ parts) =
        some (randomizer, x) := fun parts h => by
    rw [hzero parts h]
    exact hsc
  have hround2 : ∀ i ∈ one.parties.filter (· ∈ J₀.1), ∀ s, Inv₂ s →
      (wrongShareAnswer idHash s (.round2 i J₀ 0 message₀ p₁)).run.1 = some (round2 i) ∧
        Inv₂ (wrongShareAnswer idHash s (.round2 i J₀ 0 message₀ p₁)).run.2 := by
    rintro i hi s ⟨⟨hd, hcor, ht⟩, hb⟩
    rw [hsigners, List.mem_singleton] at hi
    subst hi
    have hcond : ¬(⟨0, by decide⟩ ∈ s.corrupt ∨ ⟨0, by decide⟩ ∉ J₀.1 ∨ s.bound 0 ≠ some message₀) := by
      simp [hcor, J₀, hb]
    simp only [wrongShareAnswer, answer, hcond, ↓reduceIte, bottomOnce, ht]
    dsimp only [bind, pure, Id.run]
    rw [hd, hc]
    refine ⟨?_, ⟨hd, hcor, ht⟩, hb⟩
    rw [eq_run (signRound2 _ _ _ _ _ _ _ _), signRound2_run idHash _ _ J₀ _ 0 message₀ _ (hsc' _ fun j _ => ?_)]
    · rfl
    · rw [hparty j, Function.update_self]
      rfl
  obtain ⟨p₂, hp₂, -, hpg₂⟩ := collect_run (Vector.replicate V none)
    (fun i sk => wrongShareAnswer idHash sk (.round2 i J₀ 0 message₀ p₁)) round2 Inv₂ Inv₂ (fun _ h => h) _
    hround2 s₂ hpost₁
  generalize collect (Vector.replicate V none) (fun i sk => wrongShareAnswer idHash sk (.round2 i J₀ 0 message₀ p₁))
    (one.parties.filter (· ∈ J₀.1)) s₂ = R₂ at hp₂ ⊢
  obtain ⟨r₂, s₃⟩ := R₂
  dsimp only [Id.run] at hp₂ ⊢
  subst hp₂
  dsimp only
  obtain ⟨l, hl⟩ := exists_lt_of_signCodeword (by rw [← eq_run]; exact hsc)
  have hends : (HashSig.ofFnInOrder V fun i => chain idHash.lanes dealer₀.publicParam .bottom 0 i x[i]
      (CHAIN_LENGTH - 1 - x[i]) (by have := x[i].isLt; omega) (combineChains J₀ zeroRows x p₂)[i]).run ≠
      zeroRows.map (·.2.2) := fun h => by
    have h' := congrArg (·[l]) h
    simp only [HashSig.ofFnInOrder_run, chain_idHash, combineChains, Fin.getElem_fin, Vector.getElem_ofFn,
      Vector.getElem_map] at h'
    have hcomb : (combine J₀ fun j => (p₂ j)[l.val].getD ⟨0, 0⟩) = ⟨1, 0⟩ := by
      rw [combine_congr J₀ (parts' := fun _ => ⟨1, 0⟩) fun j _ => ?_]
      · rw [combine, hsigners]
        rfl
      · rw [hpg₂ j (by rw [hsigners, hparty j]; exact List.mem_singleton_self _)]
        have hl' : (x[l.val]).val < CHAIN_LENGTH - 1 := hl
        simp [round2, wrongParts, hl']
    rw [hcomb] at h'
    have hrow : zeroRows[l.val] = (⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩) := by simp [zeroRows]
    rw [hrow] at h'
    generalize x[l.val] = y at hl h'
    obtain ⟨v, hv⟩ := y
    have h3 : v < 3 := hl
    interval_cases v <;> simp [unmask, Tsig.xor] at h'
  rw [hrows, eq_run (HashSig.ofFnInOrder _ _)]
  simp only [hends, ne_eq, not_false_eq_true, ite_true]
  rfl

/-- One wrong part of round 2 breaks `SignsCorrectly`. -/
theorem not_signsCorrectly_wrongShare : ¬ SignsCorrectly (C := one) wrongShareAnswer :=
  fun h => ok_of_signsCorrectly h idHash dealer₀ J₀ 0 message₀ quorumRun_wrongShare

end ThresholdLeanXmss.Tsig.Test
