module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.SeedCollision

/-!
# The copy calls of the seed phase

The honest operators of the seed phase call no cell that the four setup inputs avoid.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open EthLib.Cryptography.Hash.Keccak (digestEquiv Lanes4)
open OracleComp OracleSpec ENNReal

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS
attribute [local instance 10] Classical.propDecidable

variable {C : Committee} {E : Type}

/-- **Cells that setup avoids**. Commitment, key derivation, shared-key and vote inputs all lie
outside the counted region. -/
structure SetupFree (Pd : HashInput → Prop) : Prop where
  commit : ∀ phase (i j : C.Party) reveal, ¬ Pd (commitBytes phase i j reveal)
  derive : ∀ phase kind parts, ¬ Pd (deriveBytes phase kind parts)
  sharedKeys : ∀ phase keys, ¬ Pd (sharedKeysBytes phase keys)
  voteSeed : ∀ publicParam, ¬ Pd (voteSeedBytes publicParam)

/-- An input with a tag other than the copy tag is no copy cell. -/
theorem not_copyCell_of_tag {name : String} (hname : name.toUTF8.size ≤ 32)
    (hne : Tsig.tag name ≠ Tsig.tag "thlxmss-copy") (rest : List UInt8) :
    ¬ CopyCell (Tsig.tag name ++ rest) := by
  rintro ⟨v, e⟩
  change Tsig.tag name ++ rest = Tsig.tag "thlxmss-copy" ++ bitsBytes v at e
  exact hne (List.append_inj e (by rw [Tsig.length_tag _ hname, Tsig.length_tag _ (by decide)])).1

/-- The setup avoids the copy cells. -/
private theorem setupFree_copyCell : SetupFree (C := C) CopyCell where
  commit phase i j reveal := by
    unfold commitBytes
    rw [List.append_assoc]
    exact not_copyCell_of_tag (by decide) (by decide +kernel) _
  derive phase kind parts := by
    unfold deriveBytes
    rw [List.append_assoc]
    exact not_copyCell_of_tag (by decide) (by decide +kernel) _
  sharedKeys phase keys := by
    unfold sharedKeysBytes
    rw [List.append_assoc]
    exact not_copyCell_of_tag (by decide) (by decide +kernel) _
  voteSeed publicParam := by
    unfold voteSeedBytes
    rw [List.append_assoc]
    exact not_copyCell_of_tag (by decide) (by decide +kernel) _

section Free

variable {Pd : HashInput → Prop} (free : SetupFree (C := C) Pd) (aes : Aes) (D : Coalition C)

include free

omit free in
/-- A hash call of the byte oracle at an input out of `Pd`, read through `f`, calls no cell. -/
private theorem liftStreams_query_free {α : Type} (b : HashInput) (f : HashOutput → α) (hb : ¬ Pd b) :
    IsQueryBoundP (Dkg.liftStreams (C := C) (f <$> (query (spec := unifSpec + HashSpec) (.inr b) :
      OracleComp (unifSpec + HashSpec) _))) (WorldCounted (hs := HashSpec) (C := C) Pd) 0 :=
  liftStreams_bound ((isQueryBoundP_map_iff _ _ _).2 ((isQueryBoundP_query_iff _ _ _).2
    fun h => absurd h hb))

omit free in
/-- Coins call no hash oracle. -/
private theorem liftComp_free {β : Type} (x : ProbComp β) :
    IsQueryBoundP (liftComp x (unifSpec + StreamWorld HashSpec C))
      (WorldCounted (hs := HashSpec) (C := C) Pd) 0 := by
  induction x using OracleComp.inductionOn with
  | pure b =>
    rw [liftComp_pure]
    exact isQueryBoundP_pure _ _ _
  | query_bind t k ih =>
    rw [liftComp_bind, liftComp_query]
    have hq : ((OracleSpec.query t).cont <$> liftM (OracleSpec.query (OracleSpec.query t).input) :
        OracleComp (unifSpec + StreamWorld HashSpec C) _) =
        liftM (OracleSpec.query (spec := unifSpec + StreamWorld HashSpec C) (Sum.inl t)) :=
      rfl
    rw [hq, isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl id, fun u => by simpa [WorldCounted] using ih u⟩

private theorem derive_free (phase : Phase) (kind : KeyKind) (parts : List Seed) :
    IsQueryBoundP ((hiddenHash (romHash C aes) D).derive phase kind parts)
      (WorldCounted (hs := HashSpec) (C := C) Pd) 0 :=
  liftStreams_query_free (deriveBytes phase kind parts)
    (fun v => Lanes4.read ⟨(digestEquiv v).toArray⟩ 0) (free.derive phase kind parts)

private theorem commit_free (phase : Phase) (i j : C.Party) (reveal : List Seed) :
    IsQueryBoundP ((hiddenHash (romHash C aes) D).commit phase i j reveal)
      (WorldCounted (hs := HashSpec) (C := C) Pd) 0 :=
  liftStreams_query_free (commitBytes phase i j reveal)
    (fun v => Lanes4.read ⟨(digestEquiv v).toArray⟩ 0) (free.commit phase i j reveal)

/-- `deriveKeys` calls no cell of `Pd`. -/
private theorem deriveKeys_free (phase : Phase) (i : C.Party) (view : C.Party → Parts C) :
    IsQueryBoundP (deriveKeys (hiddenHash (romHash C aes) D) phase i view)
      (WorldCounted (hs := HashSpec) (C := C) Pd) 0 := by
  unfold deriveKeys
  dsimp only
  split_ifs <;> refine isQueryBoundP_bind_zero _ _
    (by first | exact derive_free free aes D _ _ _ | exact isQueryBoundP_pure _ _ _)
    fun parameter => ?_
  all_goals
    refine isQueryBoundP_bind_zero _ _ (isQueryBoundP_mapM_zero _ (fun T => ?_) C.terms)
      fun term => ?_
    · split_ifs
      · exact derive_free free aes D _ _ _
      · exact isQueryBoundP_pure _ _ _
    refine isQueryBoundP_bind_zero _ _ (isQueryBoundP_mapM_zero _ (fun j => ?_) C.parties)
      fun pair => isQueryBoundP_pure _ _ _
    · split_ifs
      · exact isQueryBoundP_pure _ _ _
      · exact derive_free free aes D _ _ _

/-- The setup with commit, reveal and echo calls no cell of `Pd`. -/
private theorem commitRevealEcho_free (phase : Phase) (i : C.Party) (own : Parts C) :
    IsQueryBoundP (commitRevealEcho (E := E) (G := RealSpec) (hiddenHash (romHash C aes) D)
      phase i own).run (PartyCounted (hs := HashSpec) (C := C) (E := E) Pd) 0 := by
  unfold commitRevealEcho
  refine optionT_bind_bound (n := 0) (m := 0) (localStep_bound
    (isQueryBoundP_mapM_zero _ (fun j => commit_free free aes D _ _ _ _) _)) (fun commitments => ?_)
    (by omega)
  refine optionT_bind_bound (n := 0) (m := 0) (exchange_bound _) (fun committed => ?_) (by omega)
  refine optionT_bind_bound (n := 0) (m := 0) (exchange_bound _) (fun revealed => ?_) (by omega)
  refine optionT_bind_bound (n := 0) (m := 0) (localStep_bound
    (isQueryBoundP_mapM_zero _ (fun j => commit_free free aes D _ _ _ _) _)) (fun opens => ?_)
    (by omega)
  refine optionT_bind_bound (n := 0) (m := 0) (require_bound _) (fun _ => ?_) (by omega)
  refine optionT_bind_bound (n := 0) (m := 0) (localStep_bound (deriveKeys_free free aes D _ _ _))
    (fun keys => ?_) (by omega)
  refine optionT_bind_bound (n := 0) (m := 0) (localStep_bound (isQueryBoundP_mapM_zero _
    (fun j => liftStreams_query_free (sharedKeysBytes phase ((sharedTerms i j).map keys.2.1))
      (fun v => Lanes4.read ⟨(digestEquiv v).toArray⟩ 0) (free.sharedKeys _ _)) C.parties))
    (fun shared => ?_) (by omega)
  refine optionT_bind_bound (n := 0) (m := 0) (exchange_bound _) (fun received => ?_) (by omega)
  exact optionT_bind_bound (n := 0) (m := 0) (require_bound _)
    (fun _ => isQueryBoundP_pure _ _ _) (by omega)

/-- The seed generation of one operator calls no cell of `Pd`. -/
private theorem seedGen_free (i : C.Party) :
    IsQueryBoundP (seedGen (E := E) (G := RealSpec) (hiddenHash (romHash C aes) D) i).run
      (PartyCounted (hs := HashSpec) (C := C) (E := E) Pd) 0 := by
  unfold seedGen seedGenWith
  refine optionT_bind_bound (n := 0) (m := 0) (localStep_bound (liftComp_free _))
    (fun own => ?_) (by omega)
  exact optionT_bind_bound (n := 0) (m := 0) (commitRevealEcho_free free aes D .seedGen i own)
    (fun _ => isQueryBoundP_pure _ _ _) (by omega)

/-- For cells that setup avoids, seed generation costs the adversary's start budget plus its
round budget for each setup round and the vote. -/
theorem seedPhase_bound_of_free (net : NetAdversary HashSpec C E) (start step : ℕ)
    (hstart : IsQueryBoundP net.start (IsNetHash HashSpec) start)
    (hstep : ∀ state sent, IsQueryBoundP (net.round state sent) (IsNetHash HashSpec) step) :
    IsQueryBoundP (seedPhase (E := E) (hiddenHash (romHash C aes) D) D (liftNet net))
      (WorldCounted (hs := HashSpec) (C := C) Pd) (start + (setupRounds + 1) * step) := by
  have counted : ∀ t, HashCounted Pd t → IsNetHash HashSpec t := by
    rintro (_ | _) h
    · exact absurd h id
    · trivial
  have hr : ∀ state sent, IsQueryBoundP ((liftNet net).round state sent)
      (WorldCounted (hs := HashSpec) (C := C) Pd) step := fun state sent =>
    liftStreams_bound ((hstep state sent).of_imp counted)
  have sum : ∑ _j : C.Party, (0 : ℕ) = 0 := by simp
  unfold seedPhase
  refine (isQueryBoundP_bind (n := start) (m := (setupRounds + 1) * step)
    (liftStreams_bound (hstart.of_imp counted)) fun state _ => ?_).mono (by omega)
  refine (isQueryBoundP_bind (n := setupRounds * step + ∑ _j : C.Party, (0 : ℕ)) (m := step)
    (AnySpec.executePhase_bound_steps (WorldCounted Pd) D (liftNet net) step hr
    setupRounds state _ (fun _ => 0) fun j _ => seedGen_free free aes D j) fun r _ => ?_).mono
    (by rw [sum, Nat.add_one_mul]; omega)
  obtain ⟨state, keys⟩ := r
  refine (isQueryBoundP_bind (n := step) (m := 0) (voteRound_bound D (liftNet net) step hr state _
    fun j hashed hj => ?_) fun r _ => ?_).mono (le_of_eq (Nat.add_zero step))
  · obtain ⟨k, _, rfl⟩ := Option.map_eq_some_iff.1 hj
    exact liftStreams_query_free (voteSeedBytes _)
      (fun v => Lanes4.read ⟨(digestEquiv v).toArray⟩ 0) (free.voteSeed _)
  · obtain ⟨_, _⟩ := r
    exact isQueryBoundP_pure _ _ _

end Free

/-- Only the adversary spends copy queries during seed generation. Its budget covers its start,
the setup rounds and the vote. -/
theorem seedPhase_copyBound (aes : Aes) (D : Coalition C) (net : NetAdversary HashSpec C E)
    (start step : ℕ) (hstart : IsQueryBoundP net.start (IsNetHash HashSpec) start)
    (hstep : ∀ state sent, IsQueryBoundP (net.round state sent) (IsNetHash HashSpec) step) :
    IsQueryBoundP (seedPhase (E := E) (hiddenHash (romHash C aes) D) D (liftNet net))
      (WorldCounted (hs := HashSpec) (C := C) CopyCell) (start + (setupRounds + 1) * step) :=
  seedPhase_bound_of_free setupFree_copyCell aes D net start step hstart hstep

end ThresholdLeanXmss.Mpc
