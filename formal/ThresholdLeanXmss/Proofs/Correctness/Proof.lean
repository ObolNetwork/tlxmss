module

public import ThresholdLeanXmss.Proofs.Correctness.Verify

/-!
# The proof of `SignsCorrectly`

With a fixed hash, the quorum run through the operators `answer` from the state after `KeyGen`
passes its end check and gives `quorumSign` of `Proofs/Bytes/QuorumSign.lean`. That is
`honestSignature` by `quorumSign_eq`, and it verifies by `verify_honestSignature`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Tsig

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

variable {C : Committee}

attribute [local instance] digestAdd digestZero digestAddCommMonoid

/-! ## The answers of a list of operators -/

/-- Each operator of the list answers `g i`, and the first answer leads to the states `Post`. -/
theorem collect_run {SecretKey β : Type} (zero : β) (ask : C.Party → SecretKey → Id (Option β × SecretKey))
    (g : C.Party → β) (Inv Post : SecretKey → Prop) (hpost : ∀ s, Post s → Inv s) :
    ∀ signers : List C.Party,
      (∀ i ∈ signers, ∀ s, Inv s → (ask i s).run.1 = some (g i) ∧ Post (ask i s).run.2) →
      ∀ s, Inv s → ∃ p, (collect zero ask signers s).run.1 = some p ∧
        (signers ≠ [] → Post (collect zero ask signers s).run.2) ∧ ∀ i ∈ signers, p i = g i
  | [], _, _, _ => ⟨_, rfl, fun h => absurd rfl h, fun _ h => absurd h List.not_mem_nil⟩
  | i :: signers, hask, s, hs => by
      obtain ⟨h1, h2⟩ := hask i List.mem_cons_self s hs
      obtain ⟨p, hp, hpost', hpg⟩ := collect_run zero ask g Inv Post hpost signers
        (fun j hj => hask j (List.mem_cons_of_mem _ hj)) _ (hpost _ h2)
      have hnil : signers = [] → Post (collect zero ask signers (ask i s).run.2).run.2 := fun h => by
        subst h
        exact h2
      rw [collect, Id.run_bind]
      generalize ask i s = A at h1 h2 hp hpost' hnil ⊢
      obtain ⟨a, s₁⟩ := A
      dsimp only [Id.run] at h1 h2 hp hpost' hnil ⊢
      subst h1
      generalize collect zero ask signers s₁ = B at hp hpost' hnil ⊢
      obtain ⟨b, s₂⟩ := B
      dsimp only [Id.run] at hp hpost' hnil ⊢
      subst hp
      refine ⟨Function.update p i (g i), rfl, fun _ => ?_, fun j hj => ?_⟩
      · by_cases h : signers = []
        · exact hnil h
        · exact hpost' h
      · by_cases hji : j = i
        · subst hji
          exact Function.update_self ..
        · rw [Function.update_of_ne hji]
          exact hpg j ((List.mem_cons.mp hj).resolve_left hji)

/-! ## The quorum run -/

theorem combine_congr (J : C.Quorum) {parts parts' : C.Party → Digest} (h : ∀ j ∈ J.1, parts j = parts' j) :
    combine J parts = combine J parts' := by
  rw [combine_eq, combine_eq]
  exact Finset.sum_congr rfl h

theorem combineChains_congr (J : C.Quorum) (rows : Vector (Digest × Digest × Digest) V)
    (x : Vector (Fin CHAIN_LENGTH) V) {parts parts' : C.Party → Vector (Option Digest) V}
    (h : ∀ j ∈ J.1, parts j = parts' j) : combineChains J rows x parts = combineChains J rows x parts' := by
  unfold combineChains
  congr 1
  funext l
  rw [combine_congr J fun j hj => by rw [h j hj]]

variable (hash : Hash C Id)

/-! ## The end check -/

/-- An unmasked chain value at position `mu`, walked to the end, is the end in the row of `cpk`.
The opened value is `F(x_{l, mu})` below the end, and free at the end. The proof extracts the
chain step of `quorumSign_eq` (`Proofs/Bytes/Refinement.lean`). -/
theorem chain_unmask (seeds : C.Term → Seed) (publicParam : PublicParam) (e : UInt32) (l : Fin V)
    (mu : Fin CHAIN_LENGTH) (opened : Digest)
    (hopened : mu.val < CHAIN_LENGTH - 1 → opened = (F hash seeds (.chain .bottom e l mu)).run) :
    (chain hash.lanes publicParam .bottom e l mu (CHAIN_LENGTH - 1 - mu) (by have := mu.isLt; omega)
      (unmask (chainRow hash publicParam seeds e l).run mu opened)).run =
        (chainRow hash publicParam seeds e l).run.2.2 := by
  have hvalue : unmask (chainRow hash publicParam seeds e l).run mu opened =
      unmask (chainRow hash publicParam seeds e l).run mu (F hash seeds (.chain .bottom e l mu)).run := by
    by_cases hmu : mu.val < CHAIN_LENGTH - 1
    · rw [hopened hmu]
    · obtain ⟨v, hv⟩ := mu
      have h3 : v = 3 := by simp only [CHAIN_LENGTH] at hv hmu; omega
      subst h3
      rfl
  rw [hvalue, unmask_chainRow]
  have hend := unmask_chainRow hash seeds publicParam e l ⟨3, by decide⟩
  change (chainRow hash publicParam seeds e l).run.2.2 = _ at hend
  rw [hend]
  have hadd := Wots.chain_add (m := Id) (step := chainStep hash.lanes publicParam .bottom e l) (start := 0)
    (value := (F hash seeds (.chain .bottom e l ⟨0, by decide⟩)).run) (s₁ := mu.val)
    (s₂ := CHAIN_LENGTH - 1 - mu.val) (mid := mu.val) (Nat.zero_add _).symm (by have := mu.isLt; omega)
    (by have := mu.isLt; omega)
  rw [Wots.chain_steps_congr (show mu.val + (CHAIN_LENGTH - 1 - mu.val) = 3 by
    have := mu.isLt; simp only [CHAIN_LENGTH] at *; omega) _ (by decide)] at hadd
  exact congrArg Id.run hadd

/-- A value of `Id` is its run. A rewrite with it avoids a check by unfolding, which can enter the
randomizer search. -/
theorem eq_run {α : Type} (x : Id α) : x = x.run := rfl

/-- Round 2 of a signer after the search found the codeword `x`. -/
theorem signRound2_run (keys : Keys C) (i : C.Party) (J : C.Quorum) (c : Digest) (e : UInt32)
    (message : Message) (parts : C.Party → Digest) {randomizer : Randomizer} {x : Vector (Fin CHAIN_LENGTH) V}
    (h : signCodeword hash keys.publicParam c e message (combine J parts) = some (randomizer, x)) :
    (signRound2 hash keys i J c e message parts).run = some (Vector.ofFn fun l =>
      if x[l].val < CHAIN_LENGTH - 1 then some (eval hash keys i J (.chain .bottom e l x[l]) message).run
      else none) := by
  unfold signRound2
  rw [Id.run_bind]
  erw [h]
  rw [show Id.run (some (randomizer, x)) = some (randomizer, x) from rfl]
  dsimp only
  rw [Id.run_bind, HashSig.ofFnInOrder_run, Id.run_pure]
  refine congrArg (fun f => some (Vector.ofFn f)) (funext fun l => ?_)
  split <;> rfl

/-- The end check passes on the honest parts. The honest parts of round 2 unmask to chain
values that walk to the ends in the row of `cpk`. -/
theorem ends_honest (dealer : Dealer C) (J : C.Quorum) (leafIndex : LeafIndex) (message : Message)
    (row : Vector (Digest × Digest × Digest) V)
    (hrow : ∀ l : Fin V, row[l] = (chainRow hash dealer.publicParam dealer.seeds leafIndex l).run)
    (x : Vector (Fin CHAIN_LENGTH) V) :
    (HashSig.ofFnInOrder V fun i => chain hash.lanes dealer.publicParam .bottom leafIndex i x[i]
      (CHAIN_LENGTH - 1 - x[i]) (by have := x[i].isLt; omega)
      (combineChains J row x fun j => Vector.ofFn fun l =>
        if x[l].val < CHAIN_LENGTH - 1 then
          some (eval hash (dealer.keys j) j J (.chain .bottom leafIndex l x[l]) message).run
        else none)[i]).run = row.map (·.2.2) := by
  rw [HashSig.ofFnInOrder_run]
  refine Vector.ext fun l hl => ?_
  have hr := hrow ⟨l, hl⟩
  simp only [Fin.getElem_fin] at hr
  simp only [Vector.getElem_ofFn, Vector.getElem_map, combineChains, Fin.getElem_fin, hr]
  refine chain_unmask hash dealer.seeds dealer.publicParam leafIndex ⟨l, hl⟩ x[l] _ fun hx => ?_
  simp only [hx, ite_true, Option.getD_some]
  exact combine_eval hash dealer J (.chain .bottom leafIndex ⟨l, hl⟩ x[l]) message

theorem signRound2_congr (keys : Keys C) (i : C.Party) (J : C.Quorum) (c : Digest) (e : UInt32)
    (message : Message) {parts parts' : C.Party → Digest} (h : combine J parts = combine J parts') :
    signRound2 hash keys i J c e message parts = signRound2 hash keys i J c e message parts' := by
  unfold signRound2
  rw [h]

/-- The quorum run through the operators passes its end check and is `quorumSign`. -/
theorem quorumRun_answer (dealer : Dealer C) (J : C.Quorum) (leafIndex : LeafIndex) (message : Message) :
    (quorumRun hash (answer hash) dealer.publicParam (initialState dealer) J leafIndex message).run =
      .ok (quorumSign hash dealer J leafIndex message) := by
  have hans : answer hash (initialState dealer) (.tree (treeOf leafIndex)) =
      (((bottomTree hash dealer.publicParam dealer.seeds dealer.top (treeOf leafIndex)).run.map fun tree =>
        (tree, (F hash dealer.seeds (.randomizer .top (UInt32.ofNat (treeOf leafIndex).val))).run)),
        { initialState dealer with
          trees := (Function.update (fun _ => none) (treeOf leafIndex)
            (some (bottomTree hash dealer.publicParam dealer.seeds dealer.top (treeOf leafIndex)).run)) }) := by
    simp only [answer, bottomOnce, initialState, Id.run]
    generalize bottomTree hash dealer.publicParam dealer.seeds dealer.top (treeOf leafIndex) = T
    cases T <;> rfl
  unfold quorumRun quorumSign
  rw [Id.run_bind, hans, Id.run_bind]
  cases htree : (bottomTree hash dealer.publicParam dealer.seeds dealer.top (treeOf leafIndex)).run with
  | none => rfl
  | some tree =>
    dsimp only [Option.map, Id.run, initialState]
    have hmem : ∀ i, i ∈ C.parties.filter (· ∈ J.1) ↔ i ∈ J.1 := by
      simp [Committee.parties]
    have hne : C.parties.filter (· ∈ J.1) ≠ [] := by
      obtain ⟨j, hj⟩ : J.1.Nonempty := by
        rw [← Finset.card_pos, J.2]
        exact C.one_le_t
      exact List.ne_nil_of_mem ((hmem j).2 hj)
    let round1 := fun j => (eval hash (dealer.keys j) j J (.randomizer .bottom leafIndex) message).run
    let Q : SignerState C → Prop := fun s =>
      s.dealer = dealer ∧ s.corrupt = ∅ ∧ s.trees (treeOf leafIndex) = some (some tree)
    let Inv₁ : SignerState C → Prop := fun s =>
      Q s ∧ (s.bound leafIndex = none ∨ s.bound leafIndex = some message)
    let Inv₂ : SignerState C → Prop := fun s => Q s ∧ s.bound leafIndex = some message
    have hround1 : ∀ i ∈ C.parties.filter (· ∈ J.1), ∀ s, Inv₁ s →
        (answer hash s (.round1 i J leafIndex message)).run.1 = some (round1 i) ∧
          Inv₂ (answer hash s (.round1 i J leafIndex message)).run.2 := by
      rintro i hi s ⟨⟨hd, hc, ht⟩, hb⟩
      have hiJ := (hmem i).1 hi
      have hcond : ¬(i ∈ s.corrupt ∨ i ∉ J.1 ∨ (s.bound leafIndex).any (· ≠ message) = true) := by
        rcases hb with hb | hb <;> simp [hc, hiJ, hb]
      simp only [answer, hcond, ↓reduceIte]
      exact ⟨by rw [hd]; rfl, ⟨hd, hc, ht⟩, by simp⟩
    obtain ⟨p₁, hp₁, hpost₁, hpg₁⟩ := collect_run (⟨0, 0⟩ : Digest)
      (fun i sk => answer hash sk (.round1 i J leafIndex message)) round1 Inv₁ Inv₂
      (fun s h => ⟨h.1, Or.inr h.2⟩) _ hround1
      ⟨dealer, ∅, fun _ => none, Function.update (fun _ => none) (treeOf leafIndex) (some (some tree))⟩
      ⟨⟨rfl, rfl, by simp⟩, Or.inl rfl⟩
    have hpost₁ := hpost₁ hne
    generalize collect (⟨0, 0⟩ : Digest) (fun i sk => answer hash sk (.round1 i J leafIndex message))
      (C.parties.filter (· ∈ J.1))
      ⟨dealer, ∅, fun _ => none, Function.update (fun _ => none) (treeOf leafIndex) (some (some tree))⟩ = R₁
      at hp₁ hpost₁ ⊢
    obtain ⟨r₁, s₂⟩ := R₁
    dsimp only [Id.run] at hp₁ hpost₁ ⊢
    subst hp₁
    have hcomb : combine J p₁ = combine J fun j => eval hash (dealer.keys j) j J (.randomizer .bottom leafIndex) message :=
      combine_congr J fun j hj => hpg₁ j ((hmem j).2 hj)
    dsimp only [bind]
    rw [hcomb]
    cases hsc : signCodeword hash dealer.publicParam tree.commitments[keyOf leafIndex] leafIndex message
        (combine J fun j => eval hash (dealer.keys j) j J (.randomizer .bottom leafIndex) message) with
    | none => rfl
    | some found =>
      obtain ⟨randomizer, x⟩ := found
      dsimp only
      have hsome : ∀ i, ∃ v, (signRound2 hash (dealer.keys i) i J tree.commitments[keyOf leafIndex] leafIndex message
          fun j => eval hash (dealer.keys j) j J (.randomizer .bottom leafIndex) message) = some v := fun i => by
        unfold signRound2
        dsimp only [bind]
        rw [show (dealer.keys i).publicParam = dealer.publicParam from rfl, hsc]
        exact ⟨_, rfl⟩
      let round2 := fun j => (signRound2 hash (dealer.keys j) j J tree.commitments[keyOf leafIndex] leafIndex message
          fun j => eval hash (dealer.keys j) j J (.randomizer .bottom leafIndex) message).getD (Vector.replicate V none)
      have hround2 : ∀ i ∈ C.parties.filter (· ∈ J.1), ∀ s, Inv₂ s →
          (answer hash s (.round2 i J leafIndex message p₁)).run.1 = some (round2 i) ∧
            Inv₂ (answer hash s (.round2 i J leafIndex message p₁)).run.2 := by
        rintro i hi s ⟨⟨hd, hc, ht⟩, hb⟩
        have hiJ := (hmem i).1 hi
        have hcond : ¬(i ∈ s.corrupt ∨ i ∉ J.1 ∨ s.bound leafIndex ≠ some message) := by
          simp [hc, hiJ, hb]
        simp only [answer, hcond, ↓reduceIte, bottomOnce, ht]
        dsimp only [bind, pure, Id.run]
        rw [hd, signRound2_congr hash _ i J _ _ message
          (parts' := fun j => eval hash (dealer.keys j) j J (.randomizer .bottom leafIndex) message)
          (combine_congr J fun j hj => ?_)]
        · obtain ⟨v, hv⟩ := hsome i
          simp only [round2, hv, Option.getD_some]
          exact ⟨rfl, ⟨hd, hc, ht⟩, hb⟩
        · by_cases hji : j = i
          · subst hji
            simp
          · rw [Function.update_of_ne hji]
            exact hpg₁ j ((hmem j).2 hj)
      obtain ⟨p₂, hp₂, -, hpg₂⟩ := collect_run (Vector.replicate V none)
        (fun i sk => answer hash sk (.round2 i J leafIndex message p₁)) round2 Inv₂ Inv₂ (fun _ h => h) _
        hround2 s₂ hpost₁
      generalize collect (Vector.replicate V none) (fun i sk => answer hash sk (.round2 i J leafIndex message p₁))
        (C.parties.filter (· ∈ J.1)) s₂ = R₂ at hp₂ ⊢
      obtain ⟨r₂, s₃⟩ := R₂
      dsimp only [Id.run] at hp₂ ⊢
      subst hp₂
      dsimp only
      rw [combineChains_congr J _ x fun j hj => hpg₂ j ((hmem j).2 hj)]
      have hround2' : round2 = fun j => Vector.ofFn fun l => if x[l].val < CHAIN_LENGTH - 1 then
          some (eval hash (dealer.keys j) j J (.chain .bottom leafIndex l x[l]) message).run else none := by
        funext j
        simp only [round2]
        rw [eq_run (signRound2 _ _ _ _ _ _ _ _), signRound2_run hash (dealer.keys j) j J _ leafIndex message _ hsc,
          Option.getD_some]
      have hrow : ∀ l : Fin V, tree.cpk[keyOf leafIndex][l] =
          (chainRow hash dealer.publicParam dealer.seeds leafIndex l).run := fun l => by
        simp only [(bottomTree_some hash htree).1, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta,
          bottomKey_treeOf_keyOf]
      rw [hround2', eq_run (HashSig.ofFnInOrder _ _), ends_honest hash dealer J leafIndex message _ hrow x]
      simp only [ne_eq, not_true_eq_false, ite_false]
      simp only [round2] at hround2'
      rw [hround2']
      rfl

/-- Under `SignsCorrectly`, each signature of a quorum verifies. -/
theorem verify_of_signsCorrectly {operators : Hash C Id → SignerState C → (request : Request C) →
    Id (OperatorSpec C request × SignerState C)} (h : SignsCorrectly operators) {hash : Hash C Id}
    {dealer : Dealer C} {J : C.Quorum} {leafIndex : LeafIndex} {message : Message} {σ : Signature}
    (hrun : (quorumRun hash (operators hash) dealer.publicParam (initialState dealer) J leafIndex message).run =
      .ok (some σ)) :
    (verifyWith hash.lanes ⟨dealer.top.root, dealer.publicParam⟩ message σ).run = true := by
  have := h hash dealer J leafIndex message
  rw [hrun] at this
  exact this

/-- Under `SignsCorrectly`, the end check of a quorum passes. -/
theorem ok_of_signsCorrectly {operators : Hash C Id → SignerState C → (request : Request C) →
    Id (OperatorSpec C request × SignerState C)} (h : SignsCorrectly operators) (hash : Hash C Id)
    (dealer : Dealer C) (J : C.Quorum) (leafIndex : LeafIndex) (message : Message) :
    (quorumRun hash (operators hash) dealer.publicParam (initialState dealer) J leafIndex message).run ≠
      .error () := fun hrun => by
  have := h hash dealer J leafIndex message
  rw [hrun] at this
  exact this

/-- `SignsCorrectly` holds for the operators of threshold leanXMSS. -/
theorem signsCorrectly (C : Committee) : SignsCorrectly (C := C) fun hash => answer hash := by
  intro hash dealer J leafIndex message
  rw [quorumRun_answer, quorumSign_eq]
  cases h : (honestSignature hash dealer leafIndex message).run with
  | none => trivial
  | some σ => exact verify_honestSignature hash dealer h

end ThresholdLeanXmss.Tsig
