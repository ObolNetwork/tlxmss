module

public import ThresholdLeanXmss.Proofs.Bytes.QuorumSign
public import ThresholdLeanXmss.Proofs.Bytes.Bytes
import EthLib.Cryptography.Proofs.Xmss.Ots
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# The output refinement of the signing

With a fixed hash, the result of an honest quorum is the result of the single-signer signing
under the derivations `thresholdPrf`.

- `combine_eval` shows that the parts of a quorum sum to `F(x)`, the correctness of `Eval'` of
  PRAWNS, Section 5.1.
- `unmask_chainRow` shows that the row of `cpk` unmasks to the chain value at each position.
-/

@[expose] public section

set_option autoImplicit false

namespace ThresholdLeanXmss.Tsig

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

variable {C : Committee}

/-! ## The sum of digests -/

/-- Digests with the sum `xor`. -/
@[reducible] def digestAdd : Add Digest := ⟨Tsig.xor⟩

@[reducible] def digestZero : Zero Digest := ⟨⟨0, 0⟩⟩

attribute [local instance] digestAdd digestZero

theorem xor_eq_add (a b : Digest) : Tsig.xor a b = a + b := rfl

theorem zero_eq : (⟨0, 0⟩ : Digest) = 0 := rfl

@[reducible] def digestAddCommMonoid : AddCommMonoid Digest where
  add_assoc a b c := by
    show Tsig.xor (Tsig.xor a b) c = Tsig.xor a (Tsig.xor b c)
    simp only [Tsig.xor, UInt64.xor_assoc]
  zero_add a := by
    show Tsig.xor ⟨0, 0⟩ a = a
    simp [Tsig.xor]
  add_zero a := by
    show Tsig.xor a ⟨0, 0⟩ = a
    simp [Tsig.xor]
  add_comm a b := by
    show Tsig.xor a b = Tsig.xor b a
    simp only [Tsig.xor, UInt64.xor_comm]
  nsmul := nsmulRec

attribute [local instance] digestAddCommMonoid

theorem add_self (a : Digest) : a + a = 0 := by
  show Tsig.xor a a = ⟨0, 0⟩
  simp [Tsig.xor]

theorem foldl_xor (l : List Digest) (a : Digest) : l.foldl Tsig.xor a = a + l.sum := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih => simp [ih, xor_eq_add, add_assoc]

theorem foldl_xor_map {α : Type} (l : List α) (g : α → Digest) (a : Digest) :
    l.foldl (fun acc j => Tsig.xor acc (g j)) a = a + (l.map g).sum := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih, xor_eq_add, add_assoc]

theorem sum_map_filter {α : Type} (l : List α) (p : α → Bool) (g : α → Digest) :
    ((l.filter p).map g).sum = (l.map fun a => if p a then g a else 0).sum := by
  induction l with
  | nil => simp
  | cons b l ih => by_cases h : p b <;> simp [h, ih]

theorem sum_terms (g : C.Term → Digest) : (C.terms.map g).sum = ∑ T, g T :=
  Finset.sum_map_toList _ _

theorem sum_parties (g : C.Party → Digest) : (C.parties.map g).sum = ∑ j, g j :=
  (Fin.sum_univ_def g).symm

variable (hash : Hash C Id)

theorem F_run (seeds : C.Term → Seed) (x : Point) :
    (F hash seeds x).run = ∑ T, (hash.prf (seeds T) x).run := by
  simp [F, foldl_xor, zero_eq, sum_terms]

theorem eval_run (keys : Keys C) (i : C.Party) (J : C.Quorum) (x : Point) (message : Message) :
    (eval hash keys i J x message).run =
      (∑ T ∈ L J i, (hash.prf (keys.seed T) x).run) +
        ∑ j ∈ Finset.univ.filter (fun j => j ∈ J.1 ∧ j ≠ i),
          (hash.mask (keys.pairKey j) x message J).run := by
  simp [eval, foldl_xor, zero_eq, sum_map_filter, sum_terms, sum_parties, Finset.sum_filter]

theorem combine_eq (J : C.Quorum) (parts : C.Party → Digest) : combine J parts = ∑ j ∈ J.1, parts j := by
  simp [combine, foldl_xor_map, zero_eq, sum_map_filter, sum_parties]

theorem pairOf_comm (i j : C.Party) (h : i ≠ j) : C.pairOf i j h = C.pairOf j i (Ne.symm h) := by
  unfold Committee.pairOf
  split_ifs with h1 h2 h2
  · exact absurd (h1.trans h2) (lt_irrefl _)
  · rfl
  · rfl
  · exact absurd (le_antisymm (not_lt.mp h2) (not_lt.mp h1)) h

/-- A term of `t - 1` operators has a holder in each quorum of `t` operators. -/
theorem sdiff_nonempty (J : C.Quorum) (T : C.Term) : (J.1 \ T.1).Nonempty := by
  rw [← Finset.card_pos]
  have := Finset.le_card_sdiff T.1 J.1
  have := C.one_le_t
  rw [J.2, T.2] at *
  omega

theorem mem_L (J : C.Quorum) (T : C.Term) (i : C.Party) :
    T ∈ L J i ↔ (J.1 \ T.1).min' (sdiff_nonempty J T) = i := by
  simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← Finset.coe_min' (sdiff_nonempty J T), WithTop.coe_eq_coe]

theorem combine_eval (dealer : Dealer C) (J : C.Quorum) (x : Point) (message : Message) :
    combine J (fun i => (eval hash (dealer.keys i) i J x message).run) = (F hash dealer.seeds x).run := by
  rw [combine_eq, F_run]
  simp only [eval_run, Finset.sum_add_distrib]
  have terms : ∑ i ∈ J.1, ∑ T ∈ L J i, (hash.prf ((dealer.keys i).seed T) x).run =
      ∑ T, (hash.prf (dealer.seeds T) x).run := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := J.1)
      (g := fun T => (J.1 \ T.1).min' (sdiff_nonempty J T))
      (fun T _ => (Finset.mem_sdiff.mp (Finset.min'_mem _ (sdiff_nonempty J T))).1)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hL : L J i = Finset.univ.filter fun T => (J.1 \ T.1).min' (sdiff_nonempty J T) = i := by
      ext T
      simp [mem_L]
    rw [hL]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hmin := Finset.min'_mem _ (sdiff_nonempty J T)
    rw [(Finset.mem_filter.mp hT).2] at hmin
    have hi : i ∈ C.holders T := by
      simpa [Committee.holders] using (Finset.mem_sdiff.mp hmin).2
    simp [Dealer.keys, hi]
  have masks : ∑ i ∈ J.1, ∑ j ∈ Finset.univ.filter (fun j => j ∈ J.1 ∧ j ≠ i),
      (hash.mask ((dealer.keys i).pairKey j) x message J).run = 0 := by
    have hsym : ∀ i j : C.Party, i ≠ j → (dealer.keys i).pairKey j = (dealer.keys j).pairKey i := by
      intro i j h
      simp [Dealer.keys, h, Ne.symm h, pairOf_comm i j h]
    let f : C.Party × C.Party → Digest := fun p =>
      if p.1 ≠ p.2 then (hash.mask ((dealer.keys p.1).pairKey p.2) x message J).run else 0
    have hrow : ∀ i ∈ J.1, ∑ j ∈ Finset.univ.filter (fun j => j ∈ J.1 ∧ j ≠ i),
        (hash.mask ((dealer.keys i).pairKey j) x message J).run = ∑ j ∈ J.1, f (i, j) := by
      intro i _
      simp only [f, Finset.sum_filter, ite_and]
      rw [← Finset.sum_filter]
      simp [ne_comm]
    rw [Finset.sum_congr rfl hrow, ← Finset.sum_product]
    refine Finset.sum_involution (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p _
      by_cases h : p.1 = p.2
      · simp [f, h]
      · simp only [f, ne_eq, h, not_false_eq_true, ite_true, Ne.symm h]
        rw [hsym p.1 p.2 h]
        exact add_self _
    · intro p _ hp heq
      simp only [Prod.ext_iff] at heq
      simp [f, heq.1] at hp
    · intro p hp
      simpa [Finset.mem_product, and_comm] using hp
    · intro p _
      rfl
  rw [terms, masks, add_zero]

/-! ## The chains -/

theorem bottomKey_treeOf_keyOf (leafIndex : LeafIndex) :
    bottomKey (treeOf leafIndex) (keyOf leafIndex) = leafIndex := by
  simp only [bottomKey, treeOf, keyOf, LAYER_HEIGHT]
  rw [Nat.div_add_mod]
  exact UInt32.ofNat_toNat

theorem F_chain_congr (seeds : C.Term → Seed) {layer : Layer} {e : UInt32} {i j : Fin V}
    {mu : Fin CHAIN_LENGTH} (h : i.val = j.val) :
    F hash seeds (.chain layer e i mu) = F hash seeds (.chain layer e j mu) := by
  rw [Fin.ext h]

/-- Chain `l` of key `e` starts at `F(x_{l, 0})` under `thresholdPrf`. -/
theorem chainStarts_thresholdPrf (seeds : C.Term → Seed) (publicParam : PublicParam) (layer : Layer)
    (e : UInt32) (l : Fin V) :
    (chainStarts publicParam (thresholdPrf hash seeds) layer e).run[l] =
      (F hash seeds (.chain layer e l ⟨0, by decide⟩)).run := by
  rw [chainStarts, Id.run_bind, HashSig.ofFnInOrder_run]
  change (Vector.cast (by decide) _)[l.val] = _
  rw [getElem_cast_flatMap_halves, Vector.getElem_ofFn]
  rcases Nat.mod_two_eq_zero_or_one l.val with h | h
  · simp only [thresholdPrf, halfOf, h, Id.run_bind]
    rw [F_chain_congr hash seeds (j := l) (by simp only; omega)]
    rfl
  · simp only [thresholdPrf, halfOf, h, Id.run_bind]
    rw [F_chain_congr hash seeds (i := ⟨2 * (l.val / 2) + 1, _⟩) (j := l) (by simp only; omega)]
    rfl

/-- The row of `cpk` unmasks with `F(x_{l, mu})` to the value at position `mu` of chain `l`. -/
theorem unmask_chainRow (seeds : C.Term → Seed) (publicParam : PublicParam) (e : UInt32) (l : Fin V)
    (mu : Fin CHAIN_LENGTH) :
    unmask (chainRow hash publicParam seeds e l).run mu (F hash seeds (.chain .bottom e l mu)).run =
      (chain hash.lanes publicParam .bottom e l 0 mu (by have := mu.isLt; simp only [CHAIN_LENGTH] at *; omega)
        (F hash seeds (.chain .bottom e l ⟨0, by decide⟩)).run).run := by
  obtain ⟨mu, hmu⟩ := mu
  have h4 : mu < 4 := hmu
  interval_cases mu
  · rfl
  · show xor _ _ = _
    simp only [chainRow, Id.run_bind, Id.run_pure, xor_eq_add, add_assoc, add_self, add_zero]
    rfl
  · show xor _ _ = _
    simp only [chainRow, Id.run_bind, Id.run_pure, xor_eq_add, add_assoc, add_self, add_zero]
    rfl
  · show (chainRow hash publicParam seeds e l).run.2.2 = _
    simp only [chainRow, Id.run_bind, Id.run_pure]
    rfl

/-! ## The tree and the signature -/

/-- A built bottom tree holds the rows of `chainRow` and the commitments to `F(A_rnd(e))`. -/
theorem bottomTree_some {seeds : C.Term → Seed} {publicParam : PublicParam} {top : TopTree}
    {b : Fin (2 ^ LAYER_HEIGHT)} {tree : BottomTree}
    (h : (bottomTree hash publicParam seeds top b).run = some tree) :
    tree.cpk = Vector.ofFn (fun k => Vector.ofFn fun i => (chainRow hash publicParam seeds (bottomKey b k) i).run) ∧
      tree.commitments = Vector.ofFn fun k => (commitment hash publicParam (bottomKey b k)
        (F hash seeds (.randomizer .bottom (bottomKey b k))).run).run := by
  unfold bottomTree at h
  rw [Id.run_bind, HashSig.ofFnInOrder_run, Id.run_bind, HashSig.ofFnInOrder_run, Id.run_bind,
    Id.run_bind] at h
  split at h
  · rw [Id.run_bind, Id.run_bind] at h
    split at h
    · exact absurd h (by simp)
    · rw [Id.run_pure, Option.some.injEq] at h
      subst h
      exact ⟨by simp [HashSig.ofFnInOrder_run], rfl⟩
  · exact absurd h (by simp)

/-- With a fixed hash, an honest quorum outputs `honestSignature`. That is the result of the
single-signer signing under the derivations `thresholdPrf`, with the path and the top signature of
the bottom tree. -/
theorem quorumSign_eq (dealer : Dealer C) (J : C.Quorum) (leafIndex : LeafIndex) (message : Message) :
    quorumSign hash dealer J leafIndex message = (honestSignature hash dealer leafIndex message).run := by
  unfold quorumSign honestSignature
  rw [Id.run_bind, Id.run_bind]
  cases htree : (bottomTree hash dealer.publicParam dealer.seeds dealer.top (treeOf leafIndex)).run with
  | none => rfl
  | some tree =>
    obtain ⟨hcpk, hcom⟩ := bottomTree_some hash htree
    have hc : tree.commitments[keyOf leafIndex] = (commitment hash dealer.publicParam leafIndex
        (F hash dealer.seeds (.randomizer .bottom leafIndex)).run).run := by
      simp only [hcom, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta, bottomKey_treeOf_keyOf]
    have hsc : ∀ parts, combine J parts = (F hash dealer.seeds (.randomizer .bottom leafIndex)).run →
        (signCodeword hash dealer.publicParam tree.commitments[keyOf leafIndex] leafIndex message
          (combine J parts)).run =
        (Internal.findCodeword hash.lanes dealer.publicParam .bottom leafIndex message.toArray
          (randomizerBase dealer.publicParam (thresholdPrf hash dealer.seeds) .bottom leafIndex
            message.toArray).run 0 MAX_RANDOMIZER_TRIALS).run := by
      intro parts hparts
      rw [hparts, hc, signCodeword, Id.run_bind]
      simp only [ne_eq, not_true_eq_false, ite_false, Id.run_bind]
      rfl
    have hots : (otsSign hash.lanes dealer.publicParam (thresholdPrf hash dealer.seeds) .bottom leafIndex
        message.toArray).run =
        ((Internal.findCodeword hash.lanes dealer.publicParam .bottom leafIndex message.toArray
          (randomizerBase dealer.publicParam (thresholdPrf hash dealer.seeds) .bottom leafIndex
            message.toArray).run 0 MAX_RANDOMIZER_TRIALS).run).map fun found =>
          (found.1, Vector.ofFn fun i => (chain hash.lanes dealer.publicParam .bottom leafIndex i 0
            (found.2[i]).val (by have := (found.2[i]).isLt; omega)
            (chainStarts dealer.publicParam (thresholdPrf hash dealer.seeds) .bottom leafIndex).run[i]).run) :=
      otsSign_run
    have hρ := combine_eval hash dealer J (.randomizer .bottom leafIndex) message
    dsimp only
    rw [Id.run_bind, Id.run_bind, hsc _ hρ, hots]
    have hround2 : ∀ j, (signRound2 hash (dealer.keys j) j J tree.commitments[keyOf leafIndex] leafIndex message
        fun j => (eval hash (dealer.keys j) j J (.randomizer .bottom leafIndex) message).run).run =
        ((Internal.findCodeword hash.lanes dealer.publicParam .bottom leafIndex message.toArray
          (randomizerBase dealer.publicParam (thresholdPrf hash dealer.seeds) .bottom leafIndex
            message.toArray).run 0 MAX_RANDOMIZER_TRIALS).run).map fun found =>
          Vector.ofFn fun l => if (found.2[l]).val < CHAIN_LENGTH - 1 then
            some (eval hash (dealer.keys j) j J (.chain .bottom leafIndex l found.2[l]) message).run else none := by
      intro j
      unfold signRound2
      rw [Id.run_bind]
      erw [hsc _ hρ]
      cases (Internal.findCodeword hash.lanes dealer.publicParam .bottom leafIndex message.toArray
          (randomizerBase dealer.publicParam (thresholdPrf hash dealer.seeds) .bottom leafIndex
            message.toArray).run 0 MAX_RANDOMIZER_TRIALS).run with
      | none => rfl
      | some found =>
        obtain ⟨rho, x⟩ := found
        rw [Option.map_some]
        dsimp only
        rw [Id.run_bind, HashSig.ofFnInOrder_run, Id.run_pure]
        congr 2
    cases hr : (Internal.findCodeword hash.lanes dealer.publicParam .bottom leafIndex message.toArray
        (randomizerBase dealer.publicParam (thresholdPrf hash dealer.seeds) .bottom leafIndex
          message.toArray).run 0 MAX_RANDOMIZER_TRIALS).run with
    | none => rfl
    | some found =>
      obtain ⟨rho, x⟩ := found
      simp only [hr, Option.map_some] at hround2
      have hchains : combineChains J tree.cpk[keyOf leafIndex] x (fun j =>
          Vector.ofFn fun l => if (x[l]).val < CHAIN_LENGTH - 1 then
            some (eval hash (dealer.keys j) j J (.chain .bottom leafIndex l x[l]) message).run else none) =
          Vector.ofFn fun i => (chain hash.lanes dealer.publicParam .bottom leafIndex i 0 (x[i]).val
            (by have := (x[i]).isLt; omega)
            (chainStarts dealer.publicParam (thresholdPrf hash dealer.seeds) .bottom leafIndex).run[i]).run := by
        unfold combineChains
        congr 1
        funext l
        have hrow : tree.cpk[keyOf leafIndex][l] =
            (chainRow hash dealer.publicParam dealer.seeds leafIndex l).run := by
          simp only [hcpk, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta, bottomKey_treeOf_keyOf]
        have hpart : ∀ j, (Vector.ofFn fun l => if (x[l]).val < CHAIN_LENGTH - 1 then
            some (eval hash (dealer.keys j) j J (.chain .bottom leafIndex l x[l]) message).run else none)[l] =
            if (x[l]).val < CHAIN_LENGTH - 1 then
              some (eval hash (dealer.keys j) j J (.chain .bottom leafIndex l x[l]) message).run else none := by
          intro j
          simp only [Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta]
        simp only [hpart]
        rw [hrow, chainStarts_thresholdPrf, ← unmask_chainRow]
        by_cases hx : (x[l]).val < CHAIN_LENGTH - 1
        · simp only [hx, ite_true, Option.getD_some]
          rw [combine_eval]
        · generalize x[l] = y at hx ⊢
          obtain ⟨v, hv⟩ := y
          have h3 : v = 3 := by simp only [CHAIN_LENGTH] at hv hx; omega
          subst h3
          rfl
      dsimp only
      simp only [hround2, Option.getD_some, Option.map_some, hchains]

end ThresholdLeanXmss.Tsig
