module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.CommitmentCover
public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.OpeningTrace

/-!
# Honest commitment addresses in seed generation

A sender's initial address covers its later honest reveal.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing.Commitments

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal
attribute [local instance] Classical.propDecidable
variable {C : Committee} {E : Type} (aes : Aes) (D : Coalition C)

/-- The designated commitment input for each honest sender and distinct receiver. -/
def first (parts : C.Party → Parts C) : Allowed C := fun p =>
  if p.1 ∉ D.1 ∧ p.1 ≠ p.2 then some (commitBytes .seedGen p.1 p.2
    (revealTo .seedGen (parts p.1) p.1 p.2)) else none

/-- The messages an operator receives from the honest steps and the coalition. -/
def inbox (steps : C.Party → LocalStep C E) (sent : C.Party → Mail C E) (i : C.Party) : Mail C E :=
  fun j => if j ∈ D.1 then sent j i else (steps j).delivered i

/-- The designated input from the honest sender's commitment or, otherwise, from the receiver's
reveal inbox. -/
def opened (parts : C.Party → Parts C) (steps : C.Party → LocalStep C E)
    (sent : C.Party → Mail C E) : Allowed C := fun p =>
  (first D parts p).orElse fun _ => some (commitBytes .seedGen p.1 p.2
    (Msg.hashesOf (inbox D steps sent p.2 p.1)))

/-- Each honest operator is at the reveal stage for some commit inbox. -/
def Reveal (parts : C.Party → Parts C) (steps : C.Party → LocalStep C E) : Prop :=
  ∀ i, i ∉ D.1 → ∃ committed, CoupleOpenRevealStage aes D i (parts i) committed (steps i)

private theorem not_wrong_commit (hn : C.n ≤ 256) (a : Allowed C) (j i : C.Party) (r : List Seed)
    (ha : a (j,i) = some (commitBytes .seedGen j i r)) : ¬ Wrong a (commitBytes .seedGen j i r) := by
  rintro ⟨p,hp,hne⟩
  have he := names_unique hn hp (show Names (j,i) _ from ⟨r,decodeCommit_commitBytes _ _ _ _⟩)
  exact hne (he ▸ ha)

private theorem commit_bound (hn : C.n ≤ 256) (a : Allowed C) (j i : C.Party) (r : List Seed)
    (ha : a (j,i) = some (commitBytes .seedGen j i r)) :
    IsQueryBoundP (((byteWorld (C := C) aes).emulatedHash D).commit .seedGen j i r)
      (CoupleOpenTargetQuery (Wrong a)) 0 := by
  show IsQueryBoundP ((hiddenHash (romHash C aes) D).commit .seedGen j i r) _ _
  apply coupleOpen_isQueryBoundP_liftStreams_base
  simp only [romHash, Hash.ofBytes, isQueryBoundP_map_iff]
  refine (isQueryBoundP_map_iff _ _ _).2 ?_
  exact coupleOpen_isQueryBoundP_base_query _ _ 0 fun h => (not_wrong_commit hn a j i r ha h).elim

private theorem derive_bound (a : Allowed C) (kind : KeyKind) (ps : List Seed) :
    IsQueryBoundP (((byteWorld (C := C) aes).emulatedHash D).derive .seedGen kind ps)
      (CoupleOpenTargetQuery (Wrong a)) 0 := by
  show IsQueryBoundP ((hiddenHash (romHash C aes) D).derive .seedGen kind ps) _ _
  apply coupleOpen_isQueryBoundP_liftStreams_base
  simp only [romHash, Hash.ofBytes, isQueryBoundP_map_iff]
  refine (isQueryBoundP_map_iff _ _ _).2 ?_
  apply coupleOpen_isQueryBoundP_base_query
  rintro ⟨p,⟨r,hd⟩,_⟩
  change decodeCommit .seedGen p.1 p.2 (deriveBytes .seedGen kind ps) = some r at hd
  rw [decodeCommit_eq_none _ _ _ _ (fun v e => commitBytes_ne_deriveBytes p.1 p.2 v kind ps e.symm)] at hd
  cases hd

private theorem derive_keys_bound (a : Allowed C) (i : C.Party) (view : C.Party → Parts C) :
    IsQueryBoundP (deriveKeys ((byteWorld (C := C) aes).emulatedHash D) .seedGen i view)
      (CoupleOpenTargetQuery (Wrong a)) 0 := by
  unfold deriveKeys
  refine isQueryBoundP_bind_zero _ _ (derive_bound aes D a _ _) fun _ =>
    isQueryBoundP_bind_zero _ _ (isQueryBoundP_mapM_zero _ (fun T => ?_) _) fun _ =>
    isQueryBoundP_bind_zero _ _ (isQueryBoundP_mapM_zero _ (fun j => ?_) _) fun _ =>
    isQueryBoundP_pure _ _ _
  · split_ifs
    · exact derive_bound aes D a _ _
    · exact isQueryBoundP_pure _ _ _
  · split
    · exact isQueryBoundP_pure _ _ _
    · exact derive_bound aes D a _ _

private theorem shared_bound (hn : C.n ≤ 256) (a : Allowed C) (ps : List Seed) :
    IsQueryBoundP (((byteWorld (C := C) aes).emulatedHash D).sharedKeys .seedGen ps)
      (CoupleOpenTargetQuery (Wrong a)) 0 := by
  show IsQueryBoundP ((hiddenHash (romHash C aes) D).sharedKeys .seedGen ps) _ _
  apply coupleOpen_isQueryBoundP_liftStreams_base
  simp only [romHash, Hash.ofBytes, isQueryBoundP_map_iff]
  refine (isQueryBoundP_map_iff _ _ _).2 ?_
  apply coupleOpen_isQueryBoundP_base_query
  rintro ⟨p,⟨r,hd⟩,_⟩
  rw [decodeCommit_eq_none _ _ _ _ (fun v e => ?_)] at hd
  · cases hd
  · cases setupBytes_injective (C := C) hn (show setupBytes (.sharedKeys .seedGen ps) =
      setupBytes (.commit .seedGen p.1 p.2 v) from e)

/-- Skipping self-commitments preserves coverage by the initial designated inputs when headers
are unique. -/
theorem initial_cover (hn : C.n ≤ 256) (parts : C.Party → Parts C) :
    StateT.PreservesInv (initial (E := E) aes D true parts) (Covered (first D parts)) := by
  unfold initial
  refine sequenceFin_preservesInv _ fun i => ?_
  split_ifs with hi
  · exact StateT.PreservesInv.pure' _ _
  · refine StateT.PreservesInv.bind' (StateT.preservesInv_mapM _ (fun j => ?_) _) fun _ =>
      StateT.PreservesInv.pure' _ _
    split_ifs with hij
    · exact StateT.PreservesInv.pure' _ _
    · have hne : i ≠ j := fun e => hij ⟨rfl,e⟩
      rw [← honest_commit_eq D aes]
      exact cover_hon aes (first D parts) _ (commit_bound aes D hn _ i j _ (by simp [first, hi, hne]))

/-- Each honest operator starts with a commit step for its sampled parts. -/
theorem initial_steps (parts : C.Party → Parts C) (s : TableState C) :
    ∀ z ∈ support ((initial (E := E) aes D true parts).run s),
      ∀ i, i ∉ D.1 → ∃ cs, z.1 i = commitStep aes D i (parts i) cs := by
  unfold initial
  refine coupleOpen_sequenceFin_post (fun i (st : LocalStep C E) => i ∉ D.1 → ∃ cs, st =
    commitStep aes D i (parts i) cs) _ ?_ s
  intro i u w hw hi
  simp only [hi, ite_false, StateT.run_bind, mem_support_bind_iff, StateT.run_pure, support_pure,
    Set.mem_singleton_iff] at hw
  obtain ⟨v,_,rfl⟩ := hw
  exact ⟨_,rfl⟩

private theorem after_commit (i : C.Party) (own : Parts C) (M : Mail C E) :
    ∃ st, advance ((exchangeResume fun committed =>
      exchange (revealOutbox .seedGen i own) >>= fun revealed =>
        ThresholdLeanXmss.Dkg.setupRest ((byteWorld (C := C) aes).emulatedHash D) .seedGen i own
        committed revealed >>= coupleOpenKeys) M) = pure st ∧
      CoupleOpenRevealStage aes D i own M st := by
  unfold exchangeResume
  split_ifs
  · exact ⟨_,coupleOpen_advance_pure _,.inl rfl⟩
  · exact ⟨_,advance_setup_reveal _ _ _ _,.inr rfl⟩

/-- The commit round preserves coverage and puts each honest operator at the reveal stage. -/
theorem commit_round (A : NetAdversary (StreamWorld HashSpec C) C E) (state : A.State)
    (parts : C.Party → Parts C) (steps : C.Party → LocalStep C E)
    (hs : ∀ i, i ∉ D.1 → ∃ cs, steps i = commitStep aes D i (parts i) cs)
    (s : TableState C) (hc : Covered (first D parts) s) :
    ∀ z ∈ support ((stepRound (byteWorld (C := C) aes).roles D A state steps).run s),
      Covered (first D parts) z.2 ∧ Reveal aes D parts z.1.2.1 := by
  intro z hz
  constructor
  · unfold stepRound at hz
    refine StateT.PreservesInv.bind' (cover_adv aes (first D parts) _) (fun r =>
      StateT.PreservesInv.bind' (sequenceFin_preservesInv _ fun i => ?_) fun _ =>
        StateT.PreservesInv.pure' _ _) s hc z hz
    by_cases hi : i ∈ D.1
    · cases h : steps i <;> simp only [hi, ite_true] <;> exact StateT.PreservesInv.pure' _ _
    · obtain ⟨cs,he⟩ := hs i hi
      simp only [he, commitStep, hi, ite_false]
      obtain ⟨st,hst,_⟩ := after_commit aes D i (parts i) (inbox D steps r.2 i)
      unfold inbox at hst
      rw [hst]
      exact StateT.PreservesInv.pure' _ _
  · intro i hi
    obtain ⟨cs,he⟩ := hs i hi
    have hw := coupleOpen_stepRound_wait aes D A state steps s z hz i hi _ _ he
    obtain ⟨st,hst,hrev⟩ := after_commit aes D i (parts i) (inbox D steps z.1.2.2 i)
    unfold inbox at hst
    rw [hst, support_pure, Set.mem_singleton_iff] at hw
    exact ⟨_,hw ▸ hrev⟩

private theorem opened_at (parts : C.Party → Parts C) (steps : C.Party → LocalStep C E)
    (sent : C.Party → Mail C E) (hs : Reveal aes D parts steps) (i : C.Party)
    (hok : (C.parties.any fun j => Msg.isAbort (inbox D steps sent i j)) = false) (j : C.Party) :
    opened D parts steps sent (j,i) =
      some (commitBytes .seedGen j i (Msg.hashesOf (inbox D steps sent i j))) := by
  unfold opened first
  dsimp only
  split_ifs with hj
  · obtain ⟨comm, hdone | hw⟩ := hs j hj.1
    · have ha := List.any_eq_false.1 hok j (List.mem_finRange j)
      simp [inbox, hj.1, hdone, Step.delivered, Msg.isAbort] at ha
    · simp [inbox, hj.1, hw, Step.delivered, revealOutbox, Ne.symm hj.2, Msg.hashesOf]
  · rfl

/-- Resuming the reveal stage makes no query at a commitment outside the designated inputs when
headers are unique. -/
theorem reveal_resume (hn : C.n ≤ 256) (parts : C.Party → Parts C) (steps : C.Party → LocalStep C E)
    (sent : C.Party → Mail C E) (hs : Reveal aes D parts steps) (i : C.Party)
    (committed : Mail C E) :
    IsQueryBoundP (advance ((exchangeResume fun revealed =>
      ThresholdLeanXmss.Dkg.setupRest ((byteWorld (C := C) aes).emulatedHash D) .seedGen i
        (parts i) committed revealed >>= coupleOpenKeys) (inbox D steps sent i)))
      (CoupleOpenTargetQuery (Wrong (opened D parts steps sent))) 0 := by
  unfold exchangeResume
  split_ifs with hab
  · exact isQueryBoundP_pure _ _ _
  · rw [advance_setupRest]
    let a := opened D parts steps sent
    refine isQueryBoundP_bind_zero _ _ (isQueryBoundP_mapM_zero _ (fun j => commit_bound aes D hn a j i _
      (opened_at aes D parts steps sent hs i (by simpa only [Bool.not_eq_true] using hab) j)) _)
      fun opens => ?_
    split_ifs
    · exact isQueryBoundP_bind_zero _ _ (derive_keys_bound aes D a _ _) fun _ =>
        isQueryBoundP_bind_zero _ _ (isQueryBoundP_mapM_zero _ (fun _ => shared_bound aes D hn a _) _)
          fun _ => isQueryBoundP_pure _ _ _
    · exact isQueryBoundP_pure _ _ _

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing.Commitments
