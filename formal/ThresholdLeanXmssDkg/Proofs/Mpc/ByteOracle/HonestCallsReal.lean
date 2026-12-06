module

public import ThresholdLeanXmssDkg.Proofs.Mpc.ByteOracle.HonestCallsWalk

/-!
# The honest programs by name make no keyed byte call outside the held keys

On the dealt keys of a table of placeholders, an honest program by name makes no byte call at a
keyed cell under a key outside `heldKeySet` of the seed generation (`sessionHonestCalls`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS
attribute [local instance] Classical.propDecidable

variable {C : Committee} {E : Type}

/-- Choosing a term means choosing a subset with one fewer operator than the threshold, giving
the committee's term count. -/
theorem card_term_eq : Fintype.card C.Term = termCount C := by
  convert Fintype.card_finset_len (α := C.Party) (C.t - 1)
  simp [termCount]

/-- `heldKeySet` has at most `heldKeyCount C` keys. -/
theorem card_heldKeySet_le_heldKeyCount (keys : C.Party → Option (Tsig.Keys C)) :
    (heldKeySet keys).card ≤ heldKeyCount C := by
  have h := card_heldKeySet_le keys
  rw [card_term_eq] at h
  unfold heldKeyCount
  omega

/-- The placeholder map takes a key of `Fs` or a placeholder to a key of `Fs` or a value of `v`. -/
theorem placeMap_mem {p : KeyName C → Seed} (hinj : Function.Injective p) (v : KeyName C → Seed)
    (Fs : Finset Seed) {s : Seed} (h : s ∈ Fs ∨ ∃ n, p n = s) :
    placeMap p v Finset.univ s ∈ Fs ∨ ∃ m, v m = placeMap p v Finset.univ s := by
  by_cases hs : ∃ n, p n = s
  · obtain ⟨n, rfl⟩ := hs
    rw [placeMap_p (fun a _ b _ e => hinj e) (Finset.mem_univ n)]
    exact Or.inr ⟨n, rfl⟩
  · rw [placeMap_of_ne fun n _ e => hs ⟨n, e⟩]
    exact Or.inl (h.resolve_right hs)

/-- Each key of the dealt keys is a key of the seed generation, or a fresh value with `R`. -/
theorem dealtOf_keys_mem (D : Coalition C) {S : Type}
    (y : (S × (C.Party → Option (Tsig.Keys C)) × Bool) × (C.Term → Seed) × (C.Pair → Seed))
    (R : Seed → Prop) (hfresh : ∀ T, R (y.2.1 T)) (hpairs : ∀ q, R (y.2.2 q))
    (ok : Bool) (i : C.Party) (k : Tsig.Keys C) (hk : committed ok (dealtOf D y) i = some k) :
    (∀ T, k.seed T ∈ heldKeySet y.1.2.1 ∨ R (k.seed T)) ∧
      ∀ j, k.pairKey j ∈ heldKeySet y.1.2.1 ∨ R (k.pairKey j) := by
  unfold committed at hk
  split_ifs at hk
  obtain ⟨keys, hkeys, rfl⟩ := Option.map_eq_some_iff.1 hk
  have hm := mem_heldKeySet hkeys
  refine ⟨fun T => ?_, fun j => ?_⟩
  · simp only [hiddenKeys, dealtKeys]
    split_ifs
    · exact Or.inl (hm.1 T)
    · exact Or.inr (hfresh T)
  · simp only [hiddenKeys]
    split_ifs with h1 h2
    · exact Or.inl (hm.2 j)
    · exact Or.inr (hpairs _)
    · exact Or.inl (hm.2 j)

/-- Each key of the dealt keys on placeholders is a key of the seed generation or a placeholder. -/
theorem dealtOf_placeholder_keys_mem (D : Coalition C) {S : Type}
    (x : S × (C.Party → Option (Tsig.Keys C)) × Bool) (p : KeyName C → Seed) (ok : Bool)
    (i : C.Party) (k : Tsig.Keys C)
    (hk : committed ok (dealtOf D (x, fun T => p (.term T), fun q => p (.pair q))) i = some k) :
    (∀ T, k.seed T ∈ heldKeySet x.2.1 ∨ ∃ n, p n = k.seed T) ∧
      ∀ j, k.pairKey j ∈ heldKeySet x.2.1 ∨ ∃ n, p n = k.pairKey j :=
  dealtOf_keys_mem D (x, fun T => p (.term T), fun q => p (.pair q)) (fun s => ∃ n, p n = s)
    (fun _ => ⟨_, rfl⟩) (fun _ => ⟨_, rfl⟩) ok i k hk

/-- A keyed byte call allowed under both of two distinct constant tables uses a key in `Fs`. -/
private theorem not_keyedByte_of_two {Fs : Finset Seed} {a b : Seed} (hab : a ≠ b)
    (t : (NamedWorld C (KeyCell C)).Domain)
    (h₁ : KeyedIn (fun k => k ∈ Fs ∨ ∃ _ : KeyName C, a = k) (namedQuery keyCell (fun _ => a) t))
    (h₂ : KeyedIn (fun k => k ∈ Fs ∨ ∃ _ : KeyName C, b = k) (namedQuery keyCell (fun _ => b) t)) :
    ¬ KeyedByte (C := C) (keyCell (C := C)) Fs t := by
  rcases t with _ | ((x | _) | _)
  · exact id
  · rintro ⟨k, o, e, hk⟩
    rcases h₁ k o e with h1 | ⟨_, ha⟩
    · exact hk h1
    rcases h₂ k o e with h2 | ⟨_, hb⟩
    · exact hk h2
    · exact hab (ha.trans hb.symm)
  · exact id
  · exact id

/-- If every table restricts keyed byte calls to its values and `Fs`, each keyed byte call
outside the calls by name uses a key in `Fs`. -/
theorem isQueryBoundP_keyedByte_of_tables {Fs : Finset Seed} {β : Type}
    (g : OracleComp (PartySpec (StreamWorld HashSpec C + NamedSpec C (KeyCell C)) C E RealSpec) β)
    (h : ∀ v : KeyName C → Seed, Reach (PartyQuery C E fun t =>
      KeyedIn (fun k => k ∈ Fs ∨ ∃ m, v m = k) (namedQuery keyCell v t)) (fun _ => True) g) :
    IsQueryBoundP g (AnySpec.PartyCounted (C := C) (E := E) (KeyedByte (C := C) (keyCell (C := C)) Fs))
      0 := by
  obtain ⟨b, hb⟩ : ∃ b : Seed, b ≠ zeroSeed := by
    have hs : Fintype.card Seed = 2 ^ 256 := by convert card_seed
    exact Fintype.exists_ne_of_one_lt_card (by rw [hs]; norm_num) _
  refine isQueryBoundP_zero_of_reach (fun t ht => ?_) _ (reach_and _ (h fun _ => zeroSeed) (h fun _ => b))
  rcases t with (q | _) | _
  · exact not_keyedByte_of_two hb.symm q (ht.1 q rfl) (ht.2 q rfl)
  · exact id
  · exact id

section Parties

variable (aes : Aes) (D : Coalition C) [Field E] [Algebra Bit E] (K : Constants C E)
  (F : MpcFamily C) (unkeyed : F.KeyedCellsFree) (mode : ReshareMode)

include unkeyed in
/-- The real program of an operator whose keys have `G` makes byte calls at keyed cells only under
keys of `G`. -/
private theorem sessionParty_keyedIn (G : Seed → Prop) (session : ℕ) (i : C.Party)
    (keys : Option (Tsig.Keys C)) (tree : F.Request)
    (h : ∀ k, keys = some k → (∀ T, G (k.seed T)) ∧ ∀ j, G (k.pairKey j)) :
    POk (KeyedIn G) (sessionParty F (hiddenHash (romHash C aes) D) K mode session i keys
      tree) := by
  cases keys with
  | none => exact pOk_failure
  | some k =>
    unfold sessionParty Program.party
    refine POk.bind (exec_keyedIn G aes D K _ _ _ (unkeyed.program_unkeyed _ _) _
      (ctxIn_contextOf G _ _ (h k rfl).1 (h k rfl).2)) fun s => ?_
    split
    · exact pOk_pure _
    · exact pOk_failure

include unkeyed in
/-- Under the table `v`, the program by name makes byte calls at keyed cells only under keys of
`G`, when the keys after the map `p n ↦ v n` have `G`. -/
private theorem namedParty_keyedIn (p v : KeyName C → Seed) (G : Seed → Prop) (session : ℕ) (i : C.Party)
    (keys : Option (Tsig.Keys C)) (tree : F.Request)
    (h : ∀ k, keys = some k → (∀ T, G (placeMap p v Finset.univ (k.seed T))) ∧
      ∀ j, G (placeMap p v Finset.univ (k.pairKey j))) :
    Reach (PartyQuery C E fun t => KeyedIn G (namedQuery keyCell v t)) (fun _ => True)
      (sessionParty F (namedHash aes D p Finset.univ) K mode session i keys tree).run := by
  have h1 := sessionParty_keyedIn aes D K F unkeyed mode G session i
    (keys.map (relabelKeys (placeMap p v Finset.univ))) tree fun k hk => by
      obtain ⟨k', hk', rfl⟩ := Option.map_eq_some_iff.1 hk
      exact h k' hk'
  rw [sessionParty_relabel, ← mapDkgHash_namedHash, ← mapParty_sessionParty] at h1
  exact reach_of_simulateQ_partyImpl_namedImpl keyCell v _ h1

/-- **The honest programs by name** make no byte call at a keyed cell under a key outside `Fs`. -/
def SessionHonestCalls (p : KeyName C → Seed) (keys : C.Party → Option (Tsig.Keys C))
    (Fs : Finset Seed) : Prop :=
  ∀ session j tree, j ∉ D.1 →
    IsQueryBoundP (sessionParty F (namedHash aes D p Finset.univ) K mode session j
      (keys j) tree).run
      (AnySpec.PartyCounted (C := C) (E := E) (KeyedByte (C := C) (keyCell (C := C)) Fs)) 0

include unkeyed in
/-- The honest programs by name make no keyed byte call outside `Fs`, when each of their keys is a key
of `Fs` or a placeholder. -/
private theorem sessionHonestCalls_of_mem (p : KeyName C → Seed) (hinj : Function.Injective p)
    (keys : C.Party → Option (Tsig.Keys C)) (Fs : Finset Seed)
    (hkeys : ∀ i k, keys i = some k →
      (∀ T, k.seed T ∈ Fs ∨ ∃ n, p n = k.seed T) ∧ ∀ j, k.pairKey j ∈ Fs ∨ ∃ n, p n = k.pairKey j) :
    SessionHonestCalls aes D K F mode p keys Fs := by
  intro session j tree _
  exact isQueryBoundP_keyedByte_of_tables _ fun v =>
    namedParty_keyedIn aes D K F unkeyed mode p v _ session j (keys j) tree fun k hk =>
      ⟨fun T => placeMap_mem hinj v Fs ((hkeys j k hk).1 T),
        fun i => placeMap_mem hinj v Fs ((hkeys j k hk).2 i)⟩

include unkeyed in
/-- **The honest programs of the real game by name** on the dealt keys of placeholders make no
keyed byte call outside `heldKeySet` of the seed generation. -/
theorem sessionHonestCalls {S : Type} (x : S × (C.Party → Option (Tsig.Keys C)) × Bool)
    (p : KeyName C → Seed) (hp : Placeholders x.2.1 p) :
    SessionHonestCalls aes D K F mode p
      (committed x.2.2 (dealtOf D (x, fun T => p (.term T), fun q => p (.pair q))))
      (heldKeySet x.2.1) :=
  sessionHonestCalls_of_mem aes D K F unkeyed mode p hp.1 _ _ fun i k hk =>
    dealtOf_placeholder_keys_mem D x p x.2.2 i k hk

end Parties

end ThresholdLeanXmss.Mpc
