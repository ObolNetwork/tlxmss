module

public import ThresholdLeanXmss.Proofs.Correctness.Proof

/-!
# A test of `SignsCorrectly` with bad operators

The operators `skipCheckAnswer` answer as `answer`, except that a tree request skips the build of
`bottomTree` with its check of the top signature.
Under the hash `testHash`, the honest rounds of the quorum succeed on the returned tree, its end
check passes, and the verification rejects its top signature.
So `SignsCorrectly` fails for them.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Tsig.Test

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

/-- One operator, which signs alone. -/
def one : Committee := ⟨1, le_refl 1⟩

/-- A value of `H` whose first half is a codeword. Digits 0 to 31 are 3, digits 32 to 35 are
3, 3, 3, 1, and the sum is 106. -/
def good : Lanes4 := ⟨0xFFFFFFFFFFFFFFFF, 0x7F, 0, 0⟩

/-- A value of `H` whose first half is no codeword, since its digits sum to 0. -/
def bad : Lanes4 := ⟨0, 0, 0, 0⟩

theorem codeword_good : (codeword? (halfOf 0 good)).isSome = true := by decide +kernel

theorem codeword_bad : codeword? (halfOf 0 bad) = none := by decide +kernel

theorem codeword_zero : codeword? (⟨0, 0⟩ : Digest) = none := codeword_bad

/-- `H` is `bad` on the inputs that end with the lane `1`, and `good` on the others. -/
def testHash : Hash one Id where
  lanes input := if input.back? = some 1 then bad else good
  prf _ _ := ⟨0, 0⟩
  mask _ _ _ _ := ⟨0, 0⟩

theorem back?_append_pair (xs : Array UInt64) (lo hi : UInt64) : (xs ++ #[lo, hi]).back? = some hi := by
  simp

/-- The message that the quorum signs. -/
def message₀ : Message := ⟨0, 0, 0, 0⟩

/-- Under `testHash`, each opened value opens `c = Th(...)` and the first trial is a codeword. -/
theorem signCodeword_test (publicParam : PublicParam) (e : UInt32) (ρ : Digest) :
    (signCodeword testHash publicParam (halfOf 0 good) e message₀ ρ).isSome = true := by
  obtain ⟨n, hn⟩ : ∃ n, MAX_RANDOMIZER_TRIALS = n + 1 := ⟨2 ^ 32 - 1, rfl⟩
  simp only [signCodeword, commitment, Internal.findCodeword, hashTrials, hn, Wots.findFirst, testHash]
  obtain ⟨xg, hxg⟩ := Option.isSome_iff_exists.mp codeword_good
  simp [thInput, Hash.Keccak.Lanes2.toArray, Hash.Keccak.Lanes4.toArray, message₀]
  dsimp only [bind, pure]
  simp only [halfOf, good, Fin.val_zero, ↓reduceIte] at hxg
  simp [good, trialRandomizer, hxg]

/-- Under `testHash`, round 2 of each signer finds the codeword. -/
theorem signRound2_test (keys : Keys one) (i : one.Party) (J : one.Quorum) (e : UInt32) (parts : one.Party → Digest) :
    (signRound2 testHash keys i J (halfOf 0 good) e message₀ parts).isSome = true := by
  obtain ⟨⟨randomizer, x⟩, h⟩ := Option.isSome_iff_exists.mp (signCodeword_test keys.publicParam e (combine J parts))
  unfold signRound2
  dsimp only [bind]
  rw [h]
  rfl

/-- Under `testHash`, each chain step gives the first half of `good`, since its input ends with the
lane 0. -/
theorem chainStep_test (publicParam : PublicParam) (layer : Layer) (e : UInt32) (i : Fin V)
    (mu : Fin (CHAIN_LENGTH - 1)) (value : Digest) :
    (chainStep testHash.lanes publicParam layer e i mu value).run = halfOf 0 good := by
  simp only [chainStep, th, testHash, thInput]
  dsimp only [bind, pure]
  rw [show ∀ (xs : Array UInt64) (a b c d : UInt64), (xs ++ #[a, b, c, d]).back? = some d by simp]
  rfl

/-- Under `testHash`, a walk of at least one step ends at the first half of `good`. -/
theorem chain_test (publicParam : PublicParam) (layer : Layer) (e : UInt32) (i : Fin V) (start steps : ℕ)
    (h : start + steps < CHAIN_LENGTH) (value : Digest) (hvalue : steps = 0 → value = halfOf 0 good) :
    (chain testHash.lanes publicParam layer e i start steps h value).run = halfOf 0 good := by
  cases steps with
  | zero => exact hvalue rfl
  | succ s =>
    rw [chain_succ, Id.run_bind]
    exact chainStep_test ..

/-- The rows of `cpk` of `wrongTree`. Their ends are the chain ends under `testHash`. -/
def wrongRows : Vector (Digest × Digest × Digest) V := Vector.replicate V (⟨0, 0⟩, ⟨0, 0⟩, halfOf 0 good)

/-- Under `testHash`, the end check passes on the rows `wrongRows` for each codeword and parts. -/
theorem ends_test (publicParam : PublicParam) (e : UInt32) (J : one.Quorum) (x : Vector (Fin CHAIN_LENGTH) V)
    (parts : one.Party → Vector (Option Digest) V) :
    (HashSig.ofFnInOrder V fun i => chain testHash.lanes publicParam .bottom e i x[i]
      (CHAIN_LENGTH - 1 - x[i]) (by have := x[i].isLt; omega) (combineChains J wrongRows x parts)[i]).run =
      wrongRows.map (·.2.2) := by
  rw [HashSig.ofFnInOrder_run]
  refine Vector.ext fun l hl => ?_
  rw [Vector.getElem_ofFn, Vector.getElem_map, show wrongRows[l].2.2 = halfOf 0 good by simp [wrongRows]]
  refine chain_test _ _ _ _ _ _ _ _ fun h0 => ?_
  simp only [combineChains, Fin.getElem_fin, Vector.getElem_ofFn] at h0 ⊢
  generalize x[l] = y at h0 ⊢
  obtain ⟨v, hv⟩ := y
  have h3 : v = 3 := by simp only [CHAIN_LENGTH] at hv h0; omega
  subst h3
  simp [unmask, wrongRows]

/-- A bottom tree whose commitments open under `testHash`, whose rows end at the chain ends under
`testHash`, and whose top signature has the randomizer `⟨0, 1⟩`. -/
def wrongTree : BottomTree :=
  ⟨Vector.replicate _ wrongRows, Vector.replicate _ (halfOf 0 good), ⟨0, 0⟩,
    ⟨⟨0, 1⟩, Vector.replicate V ⟨0, 0⟩, Vector.replicate LAYER_HEIGHT ⟨0, 0⟩⟩⟩

/-- The operators of `answer`, except that a tree request skips the build of `bottomTree` and its
check, and returns `wrongTree`. -/
def skipCheckAnswer (hash : Hash one Id) (st : SignerState one) :
    (request : Request one) → Id (OperatorSpec one request × SignerState one)
  | .tree b => pure (some (wrongTree, ⟨0, 0⟩), { st with trees := Function.update st.trees b (some (some wrongTree)) })
  | request => answer hash st request

/-- A dealer. `SignsCorrectly` holds for each dealer, so any one refutes it. -/
def dealer₀ : Dealer one :=
  ⟨⟨0, 0⟩, fun _ => ⟨0, 0, 0, 0⟩, fun _ => ⟨0, 0, 0, 0⟩, ⟨Vector.replicate _ (Vector.replicate V ⟨0, 0⟩), ⟨0, 0⟩⟩⟩

/-- The one operator as a quorum. -/
def J₀ : one.Quorum := ⟨Finset.univ, by rw [Finset.card_univ, Fintype.card_fin]; rfl⟩

/-- The quorum outputs a signature with the top signature of `wrongTree`. -/
theorem quorumRun_skipCheck : ∃ σ : Signature,
    (quorumRun testHash (skipCheckAnswer testHash) dealer₀.publicParam (initialState dealer₀) J₀ 0 message₀).run =
      .ok (some σ) ∧ σ.top = wrongTree.topSignature := by
  have hans : skipCheckAnswer testHash (initialState dealer₀) (.tree (treeOf 0)) =
      (some (wrongTree, ⟨0, 0⟩), ⟨dealer₀, ∅, fun _ => none,
        Function.update (fun _ => none) (treeOf 0) (some (some wrongTree))⟩) := rfl
  have hc : wrongTree.commitments[keyOf 0] = halfOf 0 good := by simp [wrongTree]
  have hrows : wrongTree.cpk[keyOf 0] = wrongRows := by simp [wrongTree]
  unfold quorumRun
  rw [Id.run_bind, hans]
  dsimp only [Id.run, bind]
  have hmem : ∀ i, i ∈ one.parties.filter (· ∈ J₀.1) := fun i => by simp [Committee.parties, J₀]
  let Q : SignerState one → Prop := fun s =>
    s.dealer = dealer₀ ∧ s.corrupt = ∅ ∧ s.trees (treeOf 0) = some (some wrongTree)
  let Inv₁ : SignerState one → Prop := fun s => Q s ∧ (s.bound 0 = none ∨ s.bound 0 = some message₀)
  let Inv₂ : SignerState one → Prop := fun s => Q s ∧ s.bound 0 = some message₀
  let round1 := fun i => (eval testHash (dealer₀.keys i) i J₀ (.randomizer .bottom 0) message₀).run
  have hround1 : ∀ i ∈ one.parties.filter (· ∈ J₀.1), ∀ s, Inv₁ s →
      (skipCheckAnswer testHash s (.round1 i J₀ 0 message₀)).run.1 = some (round1 i) ∧
        Inv₂ (skipCheckAnswer testHash s (.round1 i J₀ 0 message₀)).run.2 := by
    rintro i - s ⟨⟨hd, hcor, ht⟩, hb⟩
    have hcond : ¬(i ∈ s.corrupt ∨ i ∉ J₀.1 ∨ (s.bound 0).any (· ≠ message₀) = true) := by
      rcases hb with hb | hb <;> simp [hcor, J₀, hb]
    rw [show skipCheckAnswer testHash s (.round1 i J₀ 0 message₀) = answer testHash s (.round1 i J₀ 0 message₀)
      from rfl]
    simp only [answer, hcond, ↓reduceIte]
    exact ⟨by rw [hd]; rfl, ⟨hd, hcor, ht⟩, by simp⟩
  obtain ⟨p₁, hp₁, hpost₁, -⟩ := collect_run (⟨0, 0⟩ : Digest)
    (fun i sk => skipCheckAnswer testHash sk (.round1 i J₀ 0 message₀)) round1 Inv₁ Inv₂
    (fun s h => ⟨h.1, Or.inr h.2⟩) _ hround1
    ⟨dealer₀, ∅, fun _ => none, Function.update (fun _ => none) (treeOf 0) (some (some wrongTree))⟩
    ⟨⟨rfl, rfl, by simp⟩, Or.inl rfl⟩
  have hpost₁ := hpost₁ (List.ne_nil_of_mem (hmem ⟨0, by decide⟩))
  generalize collect (⟨0, 0⟩ : Digest) (fun i sk => skipCheckAnswer testHash sk (.round1 i J₀ 0 message₀))
    (one.parties.filter (· ∈ J₀.1))
    ⟨dealer₀, ∅, fun _ => none, Function.update (fun _ => none) (treeOf 0) (some (some wrongTree))⟩ = R₁
    at hp₁ hpost₁ ⊢
  obtain ⟨r₁, s₂⟩ := R₁
  dsimp only [Id.run] at hp₁ hpost₁ ⊢
  subst hp₁
  obtain ⟨⟨randomizer, x⟩, hsc⟩ := Option.isSome_iff_exists.mp
    (signCodeword_test dealer₀.publicParam 0 (combine J₀ p₁))
  rw [hc]
  dsimp only
  rw [hsc]
  dsimp only
  let round2 := fun i => ((signRound2 testHash (dealer₀.keys i) i J₀ (halfOf 0 good) 0 message₀
    (Function.update p₁ i (round1 i))).run).getD (Vector.replicate V none)
  have hround2 : ∀ i ∈ one.parties.filter (· ∈ J₀.1), ∀ s, Inv₂ s →
      (skipCheckAnswer testHash s (.round2 i J₀ 0 message₀ p₁)).run.1 = some (round2 i) ∧
        Inv₂ (skipCheckAnswer testHash s (.round2 i J₀ 0 message₀ p₁)).run.2 := by
    rintro i - s ⟨⟨hd, hcor, ht⟩, hb⟩
    have hcond : ¬(i ∈ s.corrupt ∨ i ∉ J₀.1 ∨ s.bound 0 ≠ some message₀) := by
      simp [hcor, J₀, hb]
    rw [show skipCheckAnswer testHash s (.round2 i J₀ 0 message₀ p₁) =
      answer testHash s (.round2 i J₀ 0 message₀ p₁) from rfl]
    simp only [answer, hcond, ↓reduceIte, bottomOnce, ht]
    dsimp only [bind, pure, Id.run]
    rw [hd, hc]
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (signRound2_test (dealer₀.keys i) i J₀ 0
      (Function.update p₁ i (round1 i)))
    refine ⟨?_, ⟨hd, hcor, ht⟩, hb⟩
    simp only [round2]
    erw [hv]
    rfl
  obtain ⟨p₂, hp₂, -, -⟩ := collect_run (Vector.replicate V none)
    (fun i sk => skipCheckAnswer testHash sk (.round2 i J₀ 0 message₀ p₁)) round2 Inv₂ Inv₂ (fun _ h => h) _
    hround2 s₂ hpost₁
  generalize collect (Vector.replicate V none) (fun i sk => skipCheckAnswer testHash sk (.round2 i J₀ 0 message₀ p₁))
    (one.parties.filter (· ∈ J₀.1)) s₂ = R₂ at hp₂ ⊢
  obtain ⟨r₂, s₃⟩ := R₂
  dsimp only [Id.run] at hp₂ ⊢
  subst hp₂
  dsimp only
  rw [hrows, eq_run (HashSig.ofFnInOrder _ _), ends_test]
  simp only [ne_eq, not_true_eq_false, ite_false]
  exact ⟨_, rfl, rfl⟩

/-- A top signature whose randomizer ends with the lane `1` leads to no root. -/
theorem layerRoot_testHash (publicParam : PublicParam) (b : ℕ) (msg : Array UInt64) (sig : LayerSignature)
    (h : sig.randomizer.hi = 1) : (layerRoot testHash.lanes publicParam .top b msg sig).run = none := by
  simp only [layerRoot, otsLeaf, messageDigest, th, testHash, thInput, Hash.Keccak.Lanes2.toArray]
  dsimp only [bind, pure]
  simp [h, bad, codeword_zero]
  rfl

/-- The verification rejects each signature whose top randomizer ends with the lane `1`. -/
theorem verify_testHash (pk : PublicKey) (σ : Signature) (h : σ.top.randomizer.hi = 1) :
    (verifyWith testHash.lanes pk message₀ σ).run = false := by
  change (verifyWith (pureHash fun x => (testHash.lanes x).run) pk message₀ σ).run = false
  rw [verifyWith_run]
  cases (layerRoot (pureHash fun x => (testHash.lanes x).run) pk.publicParam .bottom σ.leafIndex.toNat
    message₀.toArray σ.bottom).run with
  | none => rfl
  | some r =>
    rw [Option.bind_some]
    erw [layerRoot_testHash _ _ _ _ h]
    rfl

/-- The bad operators break `SignsCorrectly`. -/
theorem not_signsCorrectly_skipCheck : ¬ SignsCorrectly (C := one) skipCheckAnswer := by
  intro hcorrect
  obtain ⟨σ, hrun, htop⟩ := quorumRun_skipCheck
  exact Bool.false_ne_true ((verify_testHash _ σ (by rw [htop]; rfl)).symm.trans
    (verify_of_signsCorrectly hcorrect hrun))

end ThresholdLeanXmss.Tsig.Test
