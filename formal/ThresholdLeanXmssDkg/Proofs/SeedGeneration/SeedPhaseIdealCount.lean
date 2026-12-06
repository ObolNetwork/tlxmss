module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.SeedPhaseIdealHit

/-!
# Query counts for hidden cells

The bound counts commitments, term derivations and pair derivations separately for honest
operators and for the network adversary.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.SeedGeneration

open ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open EthLib.Cryptography.Hash.Keccak (digestEquiv Lanes4)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {C : Committee}

/-- **Kinds of hidden cells** in seed generation. Each cell holds a commitment, a term
derivation or a pair derivation. -/
inductive HiddenKind where
  | commit
  | term
  | pair
  deriving DecidableEq

variable (C) in
/-- **Cell of a given kind** in seed generation. -/
def KindCell : HiddenKind → HashInput → Prop
  | .commit, q => ∃ (i j : C.Party) (r : List Seed), q = commitBytes .seedGen i j r
  | .term, q => ∃ L, q = deriveBytes .seedGen .term L
  | .pair, q => ∃ L, q = deriveBytes .seedGen .pair L

/-- Each hidden kind uses cells of seed generation. -/
theorem seedGenCell_of_kindCell {k : HiddenKind} {q : HashInput} (h : KindCell C k q) :
    SeedGenCell C q := by
  cases k with
  | commit => exact Or.inl h
  | term =>
    obtain ⟨L, rfl⟩ := h
    exact Or.inr (Or.inl ⟨.term, L, rfl⟩)
  | pair =>
    obtain ⟨L, rfl⟩ := h
    exact Or.inr (Or.inl ⟨.pair, L, rfl⟩)

/-- The weight of a call of kind `k'` in the count of kind `k`. -/
def kindWeight (k k' : HiddenKind) : ℕ := if k = k' then 1 else 0

/-- The calls of one honest operator at the cells of kind `k`. -/
def kindCount (D : Coalition C) (k : HiddenKind) : ℕ :=
  kindWeight k .commit * (2 * D.1.card + 1) + kindWeight k .term * termCount C +
    kindWeight k .pair * D.1.card

section Calls

variable (aes : Aes) (D : Coalition C)

/-- A hash call of the byte oracle with the hidden streams, read through `f`. -/
private theorem liftStreams_query_bound_of {α : Type} (Pd : HashInput → Prop) (b : HashInput)
    (f : HashOutput → α) (n : ℕ) (hb : Pd b → 0 < n) :
    IsQueryBoundP (Dkg.liftStreams (C := C) (f <$> (query (spec := unifSpec + HashSpec) (.inr b) :
      OracleComp (unifSpec + HashSpec) _))) (WorldCounted (hs := HashSpec) (C := C) Pd) n :=
  liftStreams_bound ((isQueryBoundP_map_iff _ _ _).2 ((isQueryBoundP_query_iff _ _ _).2 hb))

private theorem commit_kind_bound (k : HiddenKind) (i j : C.Party) (reveal : List Seed) :
    IsQueryBoundP ((hiddenHash (romHash C aes) D).commit .seedGen i j reveal)
      (WorldCounted (hs := HashSpec) (C := C) (KindCell C k)) (kindWeight k .commit) :=
  liftStreams_query_bound_of _ (commitBytes .seedGen i j reveal)
    (fun v => Lanes4.read ⟨(digestEquiv v).toArray⟩ 0) _ fun h => by
      cases k with
      | commit => simp [kindWeight]
      | term =>
        obtain ⟨L, e⟩ := h
        exact absurd e (commitBytes_ne_deriveBytes _ _ _ _ _)
      | pair =>
        obtain ⟨L, e⟩ := h
        exact absurd e (commitBytes_ne_deriveBytes _ _ _ _ _)

/-- The weight of a derivation of kind `kind` in the count of kind `k`. -/
private def deriveWeight (k : HiddenKind) : KeyKind → ℕ
  | .parameter => 0
  | .term => kindWeight k .term
  | .pair => kindWeight k .pair

private theorem derive_kind_bound (k : HiddenKind) (kind : KeyKind) (parts : List Seed) :
    IsQueryBoundP ((hiddenHash (romHash C aes) D).derive .seedGen kind parts)
      (WorldCounted (hs := HashSpec) (C := C) (KindCell C k)) (deriveWeight k kind) :=
  liftStreams_query_bound_of _ (deriveBytes .seedGen kind parts)
    (fun v => Lanes4.read ⟨(digestEquiv v).toArray⟩ 0) _ fun h => by
      cases k with
      | commit =>
        obtain ⟨i, j, r, e⟩ := h
        exact absurd e.symm (commitBytes_ne_deriveBytes _ _ _ _ _)
      | term =>
        obtain ⟨L, e⟩ := h
        rw [(deriveBytes_inj e).1]
        simp [deriveWeight, kindWeight]
      | pair =>
        obtain ⟨L, e⟩ := h
        rw [(deriveBytes_inj e).1]
        simp [deriveWeight, kindWeight]

private theorem sharedKeys_kind_bound (k : HiddenKind) (keys : List Seed) :
    IsQueryBoundP ((hiddenHash (romHash C aes) D).sharedKeys .seedGen keys)
      (WorldCounted (hs := HashSpec) (C := C) (KindCell C k)) 0 :=
  liftStreams_query_bound_of _ (sharedKeysBytes .seedGen keys)
    (fun v => Lanes4.read ⟨(digestEquiv v).toArray⟩ 0) _ fun h => by
      exfalso
      cases k with
      | commit =>
        obtain ⟨i, j, r, e⟩ := h
        have := congrArg List.length e
        simp only [sharedKeysBytes, commitBytes, List.length_append,
          Tsig.length_tag "thlxmss-shared-keys" (by decide),
          Tsig.length_tag "thlxmss-commit" (by decide), List.length_cons, List.length_nil,
          length_seedsBytes] at this
        omega
      | term | pair =>
        obtain ⟨L, e⟩ := h
        have := congrArg List.length e
        simp only [sharedKeysBytes, deriveBytes, List.length_append,
          Tsig.length_tag "thlxmss-shared-keys" (by decide),
          Tsig.length_tag "thlxmss-derive" (by decide), List.length_cons, List.length_nil,
          length_seedsBytes] at this
        omega

private theorem voteSeed_kind_bound (k : HiddenKind) (publicParam : PublicParam) :
    IsQueryBoundP ((hiddenHash (romHash C aes) D).voteSeed publicParam)
      (WorldCounted (hs := HashSpec) (C := C) (KindCell C k)) 0 :=
  liftStreams_query_bound_of _ (voteSeedBytes publicParam)
    (fun v => Lanes4.read ⟨(digestEquiv v).toArray⟩ 0) _ fun h => by
      exfalso
      cases k with
      | commit =>
        obtain ⟨i, j, r, e⟩ := h
        have := congrArg List.length e
        simp only [voteSeedBytes, commitBytes, List.length_append,
          Tsig.length_tag "thlxmss-vote" (by decide),
          Tsig.length_tag "thlxmss-commit" (by decide), List.length_cons, List.length_nil,
          length_seedsBytes, Vector.length_toList] at this
        omega
      | term | pair =>
        obtain ⟨L, e⟩ := h
        have := congrArg List.length e
        simp only [voteSeedBytes, deriveBytes, List.length_append,
          Tsig.length_tag "thlxmss-vote" (by decide),
          Tsig.length_tag "thlxmss-derive" (by decide), List.length_cons, List.length_nil,
          length_seedsBytes, Vector.length_toList] at this
        omega

end Calls

section Party

variable {E : Type} (aes : Aes) (D : Coalition C) (priv : SeedPriv C)

/-- Computations in order call at most the sum of their bounds. -/
theorem isQueryBoundP_mapM_sum {κ α β : Type} {spec : OracleSpec κ} {p : κ → Prop}
    (f : α → OracleComp spec β) (w : α → ℕ) (hf : ∀ a, IsQueryBoundP (f a) p (w a)) :
    ∀ l : List α, IsQueryBoundP (l.mapM f) p (l.map w).sum
  | [] => isQueryBoundP_pure _ _ _
  | a :: l => by
    rw [List.mapM_cons, List.map_cons, List.sum_cons]
    exact (isQueryBoundP_bind (hf a) fun _ _ =>
      isQueryBoundP_bind (isQueryBoundP_mapM_sum f w hf l) fun _ _ =>
        isQueryBoundP_pure _ _ 0).mono (by omega)

private theorem sum_parties_mem (c : ℕ) :
    (C.parties.map fun j => if j ∈ D.1 then c else 0).sum = D.1.card * c := by
  rw [Committee.parties, ← Fin.sum_univ_def, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, smul_eq_mul]

private theorem sum_parties_eq (i : C.Party) (c : ℕ) :
    (C.parties.map fun j => if j = i then c else 0).sum = c := by
  rw [Committee.parties, ← Fin.sum_univ_def]
  simp

private theorem idealCommitments_kind_bound (k : HiddenKind) (i : C.Party) (own : Parts C) :
    IsQueryBoundP (idealCommitments (hiddenHash (romHash C aes) D) D priv i own)
      (WorldCounted (hs := HashSpec) (C := C) (KindCell C k)) (D.1.card * kindWeight k .commit) := by
  rw [← sum_parties_mem D]
  unfold idealCommitments
  refine isQueryBoundP_mapM_sum _ _ (fun j => ?_) _
  by_cases hj : j ∈ D.1
  · simp only [hj, not_true_eq_false, ↓reduceIte]
    exact commit_kind_bound aes D k _ _ _
  · simp only [hj, not_false_eq_true, ↓reduceIte]
    exact isQueryBoundP_pure _ _ _

private theorem idealOpens_kind_bound (k : HiddenKind) (i : C.Party) (revealed : Mail C E) :
    IsQueryBoundP (idealOpens (E := E) (hiddenHash (romHash C aes) D) D priv i revealed)
      (WorldCounted (hs := HashSpec) (C := C) (KindCell C k))
      (D.1.card * kindWeight k .commit + kindWeight k .commit) := by
  have h := isQueryBoundP_mapM_sum (p := WorldCounted (hs := HashSpec) (C := C) (KindCell C k))
    (fun j => if j ∉ D.1 ∧ j ≠ i then pure (priv.commit j i) else
      (hiddenHash (romHash C aes) D).commit .seedGen j i (Msg.hashesOf (revealed j)))
    (fun j => (if j ∈ D.1 then kindWeight k .commit else 0) +
      (if j = i then kindWeight k .commit else 0)) (fun j => ?_) C.parties
  · rw [List.sum_map_add, sum_parties_mem, sum_parties_eq] at h
    exact h
  · split_ifs with h1 h2 h3 h3 h2 h3 h3
    all_goals first
      | exact isQueryBoundP_pure _ _ _
      | exact (commit_kind_bound aes D k _ _ _).mono (by omega)
      | exact absurd (And.intro h2 h3) h1

private theorem deriveKeysIdeal_kind_bound (k : HiddenKind) (i : C.Party) (view : C.Party → Parts C) :
    IsQueryBoundP (deriveKeysIdeal (hiddenHash (romHash C aes) D) D priv i view)
      (WorldCounted (hs := HashSpec) (C := C) (KindCell C k))
      (termCount C * kindWeight k .term + D.1.card * kindWeight k .pair) := by
  have hterms : C.terms.length = termCount C := by
    rw [Committee.terms, Finset.length_toList, Finset.card_univ, Fintype.card_finset_len,
      Fintype.card_fin]
    rfl
  unfold deriveKeysIdeal
  refine (isQueryBoundP_bind (n := 0)
    (m := termCount C * kindWeight k .term + D.1.card * kindWeight k .pair)
    (derive_kind_bound aes D k .parameter _) fun _ _ => ?_).mono (le_of_eq (zero_add _))
  refine isQueryBoundP_bind (n := termCount C * kindWeight k .term)
    (m := D.1.card * kindWeight k .pair) ?_ fun _ _ => ?_
  · refine (isQueryBoundP_mapM_sum _ (fun _ => kindWeight k .term) (fun T => ?_) C.terms).mono
      (le_of_eq ?_)
    · split_ifs
      · exact derive_kind_bound aes D k .term _
      · exact isQueryBoundP_pure _ _ _
      · exact isQueryBoundP_pure _ _ _
    · rw [List.map_const', List.sum_replicate, smul_eq_mul, hterms]
  · refine (isQueryBoundP_bind (isQueryBoundP_mapM_sum _
      (fun j => if j ∈ D.1 then kindWeight k .pair else 0) (fun j => ?_) C.parties) fun _ _ =>
        isQueryBoundP_pure _ _ 0).mono (by rw [sum_parties_mem]; omega)
    split_ifs
    all_goals first
      | exact isQueryBoundP_pure _ _ _
      | exact derive_kind_bound aes D k .pair _

/-- The ideal seed generation of an honest operator calls the cells of kind `k` at most
`kindCount D k` times. -/
private theorem seedGenIdeal_kind_bound (k : HiddenKind) (i : C.Party) (own : Parts C) :
    IsQueryBoundP (seedGenIdeal (E := E) (G := RealSpec) (hiddenHash (romHash C aes) D) D priv i
      own).run (PartyCounted (hs := HashSpec) (C := C) (E := E) (KindCell C k)) (kindCount D k) := by
  have total : D.1.card * kindWeight k .commit + ((D.1.card * kindWeight k .commit +
      kindWeight k .commit) + (termCount C * kindWeight k .term + D.1.card * kindWeight k .pair)) =
      kindCount D k := by
    unfold kindCount
    ring
  unfold seedGenIdeal idealCommit idealReveal idealEcho
  refine optionT_bind_bound (localStep_bound (idealCommitments_kind_bound aes D priv k i own))
    (fun _ => ?_) (le_of_eq total)
  refine optionT_bind_bound (n := 0) (exchange_bound _) (fun _ => ?_) (le_of_eq (zero_add _))
  refine optionT_bind_bound (n := 0) (exchange_bound _) (fun _ => ?_) (le_of_eq (zero_add _))
  refine optionT_bind_bound (localStep_bound (idealOpens_kind_bound aes D priv k i _))
    (fun _ => ?_) le_rfl
  refine optionT_bind_bound (n := 0) (require_bound _) (fun _ => ?_) (le_of_eq (zero_add _))
  refine optionT_bind_bound (localStep_bound (deriveKeysIdeal_kind_bound aes D priv k i _))
    (fun keys => ?_) (le_of_eq (add_zero _))
  refine optionT_bind_bound (n := 0) (m := 0) (localStep_bound (isQueryBoundP_mapM_zero _
    (fun j => sharedKeys_kind_bound aes D k _) _)) (fun _ => ?_) le_rfl
  refine optionT_bind_bound (n := 0) (m := 0) (exchange_bound _) (fun _ => ?_) le_rfl
  exact optionT_bind_bound (require_bound _) (fun _ => isQueryBoundP_pure _ _ 0) le_rfl

end Party

section Phase

variable {E : Type} (aes : Aes) (D : Coalition C) (priv : SeedPriv C)

private theorem sum_honest (c : ℕ) :
    ∑ j : C.Party, (if j ∈ D.1 then 0 else c) = (C.n - D.1.card) * c := by
  have flip : ∀ j : C.Party, (if j ∈ D.1 then 0 else c) = if j ∈ D.1ᶜ then c else 0 := fun j => by
    by_cases h : j ∈ D.1 <;> simp [h]
  simp only [flip]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, Finset.card_compl,
    Fintype.card_fin]

/-- The total counts the adversary's budget at startup and in each round, including the vote,
plus the honest operators' calls of the specified kind. -/
private theorem seedPhaseIdealWith_kind_bound (k : HiddenKind) (net : NetAdversary HashSpec C E)
    (start step : ℕ) (hstart : IsQueryBoundP net.start (IsNetHash HashSpec) start)
    (hstep : ∀ state sent, IsQueryBoundP (net.round state sent) (IsNetHash HashSpec) step)
    (own : C.Party → Parts C) :
    IsQueryBoundP (seedPhaseIdealWith (hiddenHash (romHash C aes) D) D priv (liftNet net) own)
      (WorldCounted (hs := HashSpec) (C := C) (KindCell C k))
      (start + (setupRounds + 1) * step + (C.n - D.1.card) * kindCount D k) := by
  have counted : ∀ t, HashCounted (KindCell C k) t → IsNetHash HashSpec t := by
    rintro (_ | _) h
    · exact absurd h id
    · trivial
  have hr : ∀ state sent, IsQueryBoundP ((liftNet net).round state sent)
      (WorldCounted (hs := HashSpec) (C := C) (KindCell C k)) step := fun state sent =>
    liftStreams_bound ((hstep state sent).of_imp counted)
  unfold seedPhaseIdealWith
  refine (isQueryBoundP_bind (n := start)
    (m := (setupRounds + 1) * step + (C.n - D.1.card) * kindCount D k)
    (liftStreams_bound (hstart.of_imp counted)) fun state _ => ?_).mono (by omega)
  refine (isQueryBoundP_bind
    (n := setupRounds * step + ∑ j : C.Party, (if j ∈ D.1 then 0 else kindCount D k)) (m := step)
    (AnySpec.executePhase_bound_steps (WorldCounted (KindCell C k)) D (liftNet net) step hr setupRounds state _
      (fun j => if j ∈ D.1 then 0 else kindCount D k) fun j hj => ?_) fun r _ => ?_).mono
    (by rw [sum_honest, Nat.add_one_mul]; omega)
  · simp only [hj, ↓reduceIte]
    exact seedGenIdeal_kind_bound aes D priv k j (own j)
  · obtain ⟨state, keys⟩ := r
    refine (isQueryBoundP_bind (n := step) (m := 0) (voteRound_bound D (liftNet net) step hr state _
      fun j hashed hj => ?_) fun r _ => ?_).mono (le_of_eq (Nat.add_zero step))
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 hj
      exact voteSeed_kind_bound aes D k _
    · obtain ⟨_, _⟩ := r
      exact isQueryBoundP_pure _ _ _

/-- The ideal seed phase with a rest calls the cells of kind `k` at most the calls of the
adversary and of the rest, plus `kindCount D k` for each honest operator. -/
theorem idealRest_kind_bound (k : HiddenKind) (net : NetAdversary HashSpec C E)
    (start step tail : ℕ) (hstart : IsQueryBoundP net.start (IsNetHash HashSpec) start)
    (hstep : ∀ state sent, IsQueryBoundP (net.round state sent) (IsNetHash HashSpec) step)
    (rest : net.State × (C.Party → Option (Tsig.Keys C)) × Bool →
      OracleComp (unifSpec + StreamWorld HashSpec C) Bool)
    (hrest : ∀ z, IsQueryBoundP (rest z) (WorldCounted (hs := HashSpec) (SeedGenCell C)) tail)
    (own : C.Party → Parts C) :
    IsQueryBoundP (Prod.fst <$> seedPhaseIdealWith (hiddenHash (romHash C aes) D) D priv
        (liftNet net) own >>= rest) (WorldCounted (hs := HashSpec) (C := C) (KindCell C k))
      (start + (setupRounds + 1) * step + tail + (C.n - D.1.card) * kindCount D k) := by
  have imp : ∀ t, WorldCounted (hs := HashSpec) (C := C) (KindCell C k) t →
      WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C) t := by
    rintro (_ | _ | _) h
    · exact absurd h id
    · exact seedGenCell_of_kindCell h
    · exact absurd h id
  exact (isQueryBoundP_bind ((isQueryBoundP_map_iff _ _ _).2
    (seedPhaseIdealWith_kind_bound aes D priv k net start step hstart hstep own))
    fun z _ => (hrest z).of_imp imp).mono (by omega)

end Phase

end ThresholdLeanXmss.Dkg.SeedGeneration
