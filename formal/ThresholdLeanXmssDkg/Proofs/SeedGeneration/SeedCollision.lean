module

public import ThresholdLeanXmssDkg.Proofs.TreeGeneration.CacheDomains
public import ThresholdLeanXmssDkg.Proofs.Mpc.CopyQueries.CopyFree
public import ThresholdLeanXmssDkg.Proofs.Mpc.CeremonyGames.RunsHop

/-!
# Consistency of honest keys after seed generation

The simulation in Theorem 2 of Goyal and Song uses consistent setup keys. Here the echo compares
hashes of shared keys, so a birthday bound controls discrepancies.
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
open EthLib.Base (listEquivByteArray)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} {E : Type}

/-! ## The cells of the shared keys -/

/-- **Shared-key cell** of the byte oracle. The echo compares the hashes at these inputs. -/
def SharedKeysCell (b : HashInput) : Prop := ∃ keys : List Seed, b = sharedKeysBytes .seedGen keys

/-- An input with a tag other than the tag of the shared keys is no cell of the shared keys. -/
private theorem not_sharedKeysCell_of_tag {name : String} (hname : name.toUTF8.size ≤ 32)
    (hne : Tsig.tag name ≠ Tsig.tag "thlxmss-shared-keys") (rest : List UInt8) :
    ¬ SharedKeysCell (Tsig.tag name ++ rest) := by
  rintro ⟨keys, e⟩
  unfold sharedKeysBytes at e
  rw [List.append_assoc] at e
  exact hne (List.append_inj e (by rw [Tsig.length_tag _ hname, Tsig.length_tag _ (by decide)])).1

/-- A commitment and a list of shared keys have distinct hash tags. -/
theorem not_sharedKeysCell_commit (phase : Phase) (i j : C.Party) (reveal : List Seed) :
    ¬ SharedKeysCell (commitBytes phase i j reveal) := by
  unfold commitBytes
  rw [List.append_assoc]
  exact not_sharedKeysCell_of_tag (by decide) (by decide +kernel) _

private theorem not_sharedKeysCell_derive (phase : Phase) (kind : KeyKind) (parts : List Seed) :
    ¬ SharedKeysCell (deriveBytes phase kind parts) := by
  unfold deriveBytes
  rw [List.append_assoc]
  exact not_sharedKeysCell_of_tag (by decide) (by decide +kernel) _

private theorem not_sharedKeysCell_voteSeed (publicParam : PublicParam) :
    ¬ SharedKeysCell (voteSeedBytes publicParam) := by
  unfold voteSeedBytes
  rw [List.append_assoc]
  exact not_sharedKeysCell_of_tag (by decide) (by decide +kernel) _

/-! ## The count of the calls at the cells of the shared keys -/

/-- A hash call of the byte oracle with the hidden streams, read through `f`. -/
private theorem liftStreams_query_bound {α : Type} (b : HashInput) (f : HashOutput → α) (n : ℕ)
    (hb : SharedKeysCell b → 0 < n) :
    IsQueryBoundP (Dkg.liftStreams (C := C) (f <$> (query (spec := unifSpec + HashSpec) (.inr b) :
      OracleComp (unifSpec + HashSpec) _))) (WorldCounted (hs := HashSpec) (C := C) SharedKeysCell) n :=
  liftStreams_bound ((isQueryBoundP_map_iff _ _ _).2 ((isQueryBoundP_query_iff _ _ _).2 hb))

variable (aes : Aes) (D : Coalition C)

/-- A commitment makes no shared-key query. -/
theorem commit_bound (phase : Phase) (i j : C.Party) (reveal : List Seed) :
    IsQueryBoundP ((hiddenHash (romHash C aes) D).commit phase i j reveal)
      (WorldCounted (hs := HashSpec) (C := C) SharedKeysCell) 0 :=
  liftStreams_query_bound (commitBytes phase i j reveal) (fun v => Lanes4.read ⟨(digestEquiv v).toArray⟩ 0) 0
    fun h => absurd h (not_sharedKeysCell_commit phase i j reveal)

/-- Key derivation makes no shared-key query. -/
theorem derive_bound (phase : Phase) (kind : KeyKind) (parts : List Seed) :
    IsQueryBoundP ((hiddenHash (romHash C aes) D).derive phase kind parts)
      (WorldCounted (hs := HashSpec) (C := C) SharedKeysCell) 0 :=
  liftStreams_query_bound (deriveBytes phase kind parts) (fun v => Lanes4.read ⟨(digestEquiv v).toArray⟩ 0) 0
    fun h => absurd h (not_sharedKeysCell_derive phase kind parts)

/-- Hashing a list of shared keys makes at most one shared-key query. -/
theorem sharedKeys_bound (phase : Phase) (keys : List Seed) :
    IsQueryBoundP ((hiddenHash (romHash C aes) D).sharedKeys phase keys)
      (WorldCounted (hs := HashSpec) (C := C) SharedKeysCell) 1 :=
  liftStreams_query_bound (sharedKeysBytes phase keys) (fun v => Lanes4.read ⟨(digestEquiv v).toArray⟩ 0) 1
    fun _ => Nat.one_pos

private theorem voteSeed_bound (publicParam : PublicParam) :
    IsQueryBoundP ((hiddenHash (romHash C aes) D).voteSeed publicParam)
      (WorldCounted (hs := HashSpec) (C := C) SharedKeysCell) 0 :=
  liftStreams_query_bound (voteSeedBytes publicParam) (fun v => Lanes4.read ⟨(digestEquiv v).toArray⟩ 0) 0
    fun h => absurd h (not_sharedKeysCell_voteSeed publicParam)

/-- Coins call no hash oracle. -/
private theorem liftComp_coins_bound {β : Type} (x : ProbComp β) :
    IsQueryBoundP (liftComp x (unifSpec + StreamWorld HashSpec C))
      (WorldCounted (hs := HashSpec) (C := C) SharedKeysCell) 0 := by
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

/-- `deriveKeys` calls no cell of the shared keys. -/
private theorem deriveKeys_bound (phase : Phase) (i : C.Party) (view : C.Party → Parts C) :
    IsQueryBoundP (deriveKeys (hiddenHash (romHash C aes) D) phase i view)
      (WorldCounted (hs := HashSpec) (C := C) SharedKeysCell) 0 := by
  unfold deriveKeys
  dsimp only
  split_ifs <;> refine isQueryBoundP_bind_zero _ _
    (by first | exact derive_bound aes D _ _ _ | exact isQueryBoundP_pure _ _ _) fun parameter => ?_
  all_goals
    refine isQueryBoundP_bind_zero _ _ (isQueryBoundP_mapM_zero _ (fun T => ?_) C.terms)
      fun term => ?_
    · split_ifs
      · exact derive_bound aes D _ _ _
      · exact isQueryBoundP_pure _ _ _
    refine isQueryBoundP_bind_zero _ _ (isQueryBoundP_mapM_zero _ (fun j => ?_) C.parties)
      fun pair => isQueryBoundP_pure _ _ _
    · split_ifs
      · exact isQueryBoundP_pure _ _ _
      · exact derive_bound aes D _ _ _

/-- The setup with commit, reveal and echo calls the cells of the shared keys at most `n` times,
one time for each operator. -/
private theorem commitRevealEcho_bound (phase : Phase) (i : C.Party) (own : Parts C) :
    IsQueryBoundP (commitRevealEcho (E := E) (G := RealSpec) (hiddenHash (romHash C aes) D)
      phase i own).run (PartyCounted (hs := HashSpec) (C := C) (E := E) SharedKeysCell) C.n := by
  unfold commitRevealEcho
  refine optionT_bind_bound (n := 0) (m := C.n) (localStep_bound
    (isQueryBoundP_mapM_zero _ (fun j => commit_bound aes D _ _ _ _) _)) (fun commitments => ?_)
    (by omega)
  refine optionT_bind_bound (n := 0) (m := C.n) (exchange_bound _) (fun committed => ?_) (by omega)
  refine optionT_bind_bound (n := 0) (m := C.n) (exchange_bound _) (fun revealed => ?_) (by omega)
  refine optionT_bind_bound (n := 0) (m := C.n) (localStep_bound
    (isQueryBoundP_mapM_zero _ (fun j => commit_bound aes D _ _ _ _) _)) (fun opens => ?_)
    (by omega)
  refine optionT_bind_bound (n := 0) (m := C.n) (require_bound _) (fun _ => ?_) (by omega)
  refine optionT_bind_bound (n := 0) (m := C.n) (localStep_bound (deriveKeys_bound aes D _ _ _))
    (fun keys => ?_) (by omega)
  have shared := isQueryBoundP_mapM_one _ (fun j => sharedKeys_bound (C := C) aes D phase
    ((sharedTerms i j).map keys.2.1)) C.parties
  rw [show C.parties.length = C.n by simp [Committee.parties]] at shared
  refine optionT_bind_bound (n := C.n) (m := 0) (localStep_bound shared) (fun shared => ?_)
    (by omega)
  refine optionT_bind_bound (n := 0) (m := 0) (exchange_bound _) (fun received => ?_) (by omega)
  exact optionT_bind_bound (n := 0) (m := 0) (require_bound _)
    (fun _ => isQueryBoundP_pure _ _ _) (by omega)

/-- The seed generation of one operator calls the cells of the shared keys at most `n` times. -/
private theorem seedGen_bound (i : C.Party) :
    IsQueryBoundP (seedGen (E := E) (G := RealSpec) (hiddenHash (romHash C aes) D) i).run
      (PartyCounted (hs := HashSpec) (C := C) (E := E) SharedKeysCell) C.n := by
  unfold seedGen seedGenWith
  refine optionT_bind_bound (n := 0) (m := C.n) (localStep_bound (liftComp_coins_bound _))
    (fun own => ?_) (by omega)
  exact optionT_bind_bound (n := C.n) (m := 0) (commitRevealEcho_bound aes D .seedGen i own)
    (fun _ => isQueryBoundP_pure _ _ _) (by omega)

/-- Computations in order with no counted call make no counted call. -/
theorem isQueryBoundP_sequenceFin_zero {κ α : Type} {spec : OracleSpec κ} {p : κ → Prop} :
    ∀ {n : ℕ} (X : Fin n → OracleComp spec α), (∀ i, IsQueryBoundP (X i) p 0) →
      IsQueryBoundP (OverPermutation.sequenceFin X) p 0
  | 0, _, _ => isQueryBoundP_pure _ _ _
  | n + 1, X, h => by
    unfold OverPermutation.sequenceFin
    exact isQueryBoundP_bind_zero _ _ (h 0) fun _ => isQueryBoundP_bind_zero _ _
      (isQueryBoundP_sequenceFin_zero (fun i : Fin n => X i.succ) fun i => h i.succ)
      fun _ => isQueryBoundP_pure _ _ _

/-- A vote round with votes that call no counted cell spends only the round of the adversary. -/
theorem voteRound_bound {ι : Type} {hs : OracleSpec ι} {Pd : (unifSpec + hs).Domain → Prop}
    (D : Coalition C) (net : NetAdversary hs C E) (step : ℕ)
    (hr : ∀ state sent, IsQueryBoundP (net.round state sent) Pd step)
    (state : net.State) (vote : C.Party → Option (OracleComp (unifSpec + hs) Seed))
    (hv : ∀ j hashed, vote j = some hashed → IsQueryBoundP hashed Pd 0) :
    IsQueryBoundP (voteRound publicRoles D net state vote) Pd step := by
  unfold voteRound
  refine (isQueryBoundP_bind (n := 0) (m := step) (isQueryBoundP_sequenceFin_zero _ fun j => ?_)
    fun honest _ => ?_).mono (by omega)
  · rcases hj : vote j with _ | hashed
    · exact isQueryBoundP_pure _ _ _
    · dsimp only
      split_ifs
      · exact isQueryBoundP_pure _ _ _
      · exact (isQueryBoundP_map_iff _ _ _).2 (hv j hashed hj)
  · refine (isQueryBoundP_bind (n := step) (m := 0) (hr _ _) fun out _ => ?_).mono (by omega)
    obtain ⟨_, _⟩ := out
    exact isQueryBoundP_pure _ _ 0

/-- Seed generation counts the adversary's calls at startup and in each round, including the
vote. Each honest operator also hashes the shared keys for each receiver. -/
theorem seedPhase_bound (net : NetAdversary HashSpec C E) (start step : ℕ)
    (hstart : IsQueryBoundP net.start (IsNetHash HashSpec) start)
    (hstep : ∀ state sent, IsQueryBoundP (net.round state sent) (IsNetHash HashSpec) step) :
    IsQueryBoundP (seedPhase (E := E) (hiddenHash (romHash C aes) D) D (liftNet net))
      (WorldCounted (hs := HashSpec) (C := C) SharedKeysCell)
      (start + (setupRounds + 1) * step + C.n * C.n) := by
  have counted : ∀ t, HashCounted SharedKeysCell t → IsNetHash HashSpec t := by
    rintro (_ | _) h
    · exact absurd h id
    · trivial
  have hr : ∀ state sent, IsQueryBoundP ((liftNet net).round state sent)
      (WorldCounted (hs := HashSpec) (C := C) SharedKeysCell) step := fun state sent =>
    liftStreams_bound ((hstep state sent).of_imp counted)
  have sum : ∑ _j : C.Party, C.n = C.n * C.n := by simp
  unfold seedPhase
  refine (isQueryBoundP_bind (n := start) (m := (setupRounds + 1) * step + C.n * C.n)
    (liftStreams_bound (hstart.of_imp counted)) fun state _ => ?_).mono (by omega)
  refine (isQueryBoundP_bind (n := setupRounds * step + ∑ _j : C.Party, C.n) (m := step)
    (AnySpec.executePhase_bound_steps (WorldCounted SharedKeysCell) D (liftNet net) step hr
    setupRounds state _ (fun _ => C.n) fun j _ => seedGen_bound aes D j) fun r _ => ?_).mono
    (by rw [sum, Nat.add_one_mul]; omega)
  obtain ⟨state, keys⟩ := r
  refine (isQueryBoundP_bind (n := step) (m := 0) (voteRound_bound D (liftNet net) step hr state _ fun j hashed hj => ?_)
    fun r _ => ?_).mono (le_of_eq (Nat.add_zero step))
  · obtain ⟨k, _, rfl⟩ := Option.map_eq_some_iff.1 hj
    exact voteSeed_bound aes D _
  · obtain ⟨_, _⟩ := r
    exact isQueryBoundP_pure _ _ _

/-! ## The bound on honest keys that differ -/

variable (C) (E) in
/-- **Collision condition for seed generation**. If two honest operators keep inconsistent
keys, two distinct shared-key cells in the cache have the same answer. -/
def SeedPhaseCollides : Prop :=
  ∀ (D : Coalition C) (net : NetAdversary HashSpec C E) (w : World HashSpec C)
    (z : (net.State × (C.Party → Option (Tsig.Keys C)) × Bool) × World HashSpec C),
    z ∈ support ((simulateQ worldImpl
      (seedPhase (hiddenHash (romHash C aes) D) D (liftNet net))).run w) →
    seedsDiffer D (committed z.1.2.2 z.1.2.1) = true →
    CacheHasCollision (regionCache SharedKeysCell z.2.1)

/-- Each shared-key cell has the full answer space of the byte oracle. -/
theorem sharedKeysCell_card (b : HashInput) (_ : SharedKeysCell b) :
    2 ^ 256 ≤ Fintype.card (HashSpec.Range b) := by
  rw [Fintype.card_bitVec]
  exact le_of_eq rfl

/-- The honest calls of the shared keys and the counted calls of the adversary fit in the bound of
the seed generation. -/
theorem sharedKeysCount_le (q : ℕ) : q + C.n * C.n ≤ q + seedGenSecrets C := by
  unfold seedGenSecrets
  nlinarith [Nat.zero_le (C.n * (1 + termCount C + C.n)), Nat.zero_le (C.n.choose 2)]

/-- Consistent seeds after the seed generation, from the claim that honest keys differ only after
a collision of the shared keys. The bound is the birthday bound of the count `seedPhase_bound`. -/
theorem seedPhaseConsistent_of_collides (Th : HashInput → HashOutput)
    (collides : SeedPhaseCollides C E aes) : SeedPhaseConsistent C E aes Th := by
  intro D net start step q hq hstart hstep
  have adds := adds_simulateQ_worldImpl sharedKeysCell_card _ _ (seedPhase_bound aes D net start step
    hstart hstep)
  have empty : ∀ b, SharedKeysCell b → (baseCache Th, (∅ : (StreamInput C →ₒ Bit).QueryCache)).1 b = none := by
    rintro _ ⟨keys, rfl⟩
    exact baseCache_setupBytes (C := C) Th (.sharedKeys .seedGen keys)
  have birthday := collision_le_of_adds adds _ empty
  have count : (start + (setupRounds + 1) * step + C.n * C.n) ^ 2 ≤ (q + seedGenSecrets C) ^ 2 :=
    Nat.pow_le_pow_left ((Nat.add_le_add_right hq _).trans (sharedKeysCount_le q)) 2
  rw [StateT.run'_eq, prEvent_map]
  refine (prEvent_mono_of_support _ _ _ fun z hz hd => collides D net _ z hz hd).trans
    (birthday.trans ((birthdaySum_zero_le_ofReal _).trans (ENNReal.ofReal_le_ofReal ?_)))
  unfold seedGenHashError
  gcongr

end ThresholdLeanXmss.Dkg.SeedGeneration
