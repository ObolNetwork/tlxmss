module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.IdealCount

/-!
# The signing oracle avoids the cells of the seed generation

The key calls read PRF or mask inputs.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing.QueryCount

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable
attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS sampleSeeds samplePairKeys

variable {C : Committee}

private def safe : ((unifSpec + HashSpec) + KeySpec C).Domain → Prop
  | .inl (.inr x) => ¬ SeedGenCell C x
  | _ => True

private theorem liftSafe {α : Type} (oa : OracleComp (unifSpec + HashSpec) α)
    (h : AllQueriesSatisfy oa (fun t => ¬ HashCounted (SeedGenCell C) t)) :
    AllQueriesSatisfy (KeyM.lift (C := C) oa) safe := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact allQueriesSatisfy_pure _ _
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at h
    unfold KeyM.lift
    rw [liftComp_bind, liftComp_liftM_query]
    refine allQueriesSatisfy_bind ?_ fun u => ih u (h.2 u)
    cases t with
    | inl n =>
      exact (allQueriesSatisfy_query_iff (spec := (unifSpec + HashSpec) + KeySpec C) (.inl (.inl n)) _).2 trivial
    | inr x =>
      exact (allQueriesSatisfy_query_iff (spec := (unifSpec + HashSpec) + KeySpec C) (.inl (.inr x)) _).2 h.1

private theorem lanesSafe (aes : Aes) (x : Array UInt64) :
    AllQueriesSatisfy ((romHash C aes).lanes x) (fun t => ¬ HashCounted (SeedGenCell C) t) := by
  rw [romHash_lanes_eq]
  exact allQueries_map _ ((allQueriesSatisfy_query_iff _ _).2 (lanesBytes_not_seedGenCell x))

private theorem keyFSafe (D : Coalition C) (pub : HeldPublic C) (x : Tsig.Point) :
    AllQueriesSatisfy (keyF (hs := HashSpec) D pub x) safe := by
  unfold keyF
  refine allQueriesSatisfy_bind (allQueries_mapM _ (fun _ => ?_) _) fun _ => allQueriesSatisfy_pure _ _
  split
  · exact (allQueriesSatisfy_query_iff _ _).2 trivial
  · exact allQueriesSatisfy_pure _ _

private theorem evalSafe (i : C.Party) (J : C.Quorum) (x : Tsig.Point) (m : Message) :
    AllQueriesSatisfy (keyedEval (hs := HashSpec) i J x m) safe := by
  unfold keyedEval
  refine allQueriesSatisfy_bind (allQueries_mapM _ (fun _ => ?_) _) fun _ =>
    allQueriesSatisfy_bind (allQueries_mapM _ (fun _ => ?_) _) fun _ => allQueriesSatisfy_pure _ _
  all_goals exact (allQueriesSatisfy_query_iff _ _).2 trivial

variable (aes : Aes) (D : Coalition C)

private abbrev SignQueries.H := (romHash C aes).toHash

open SignQueries (H)
private abbrev SignQueries.lane (x : Array UInt64) := KeyM.lift (C := C) ((H (C := C) aes).lanes x)

open SignQueries (lane)

private theorem publicSafe (x : Array UInt64) : AllQueriesSatisfy (lane (C := C) aes x) safe :=
  liftSafe _ (lanesSafe aes x)

private theorem prfSafe (pub : HeldPublic C) (p : PublicParam) (a : Address) (suffix : Array UInt64) :
    AllQueriesSatisfy (prfFrom (lane aes) (keyF D pub) p a suffix) safe := by
  cases a <;> simp only [prfFrom]
  all_goals first
    | exact allQueriesSatisfy_pure _ _
    | exact allQueriesSatisfy_bind (keyFSafe _ _ _) fun _ => allQueriesSatisfy_bind (keyFSafe _ _ _)
        fun _ => allQueriesSatisfy_pure _ _
    | exact allQueriesSatisfy_bind (keyFSafe _ _ _) fun _ => publicSafe aes _

private theorem topSignSafe (pub : HeldPublic C) (p : PublicParam) (top : GenTree) (b) (root) :
    AllQueriesSatisfy (topSignFrom (lane aes) (keyF D pub) p top b root) safe := by
  unfold topSignFrom
  refine allQueriesSatisfy_bind (keyFSafe _ _ _) fun _ =>
    allQueriesSatisfy_bind (publicSafe aes _) fun _ => ?_
  dsimp only
  split
  · exact allQueriesSatisfy_pure _ _
  · refine allQueriesSatisfy_bind (publicSafe aes _) fun _ =>
      allQueriesSatisfy_bind (allQueries_findCodeword _ (fun x _ => publicSafe aes x) _ _ _ _ _ _ _)
        fun r => ?_
    rcases r with _ | ⟨_, x⟩
    · exact allQueriesSatisfy_pure _ _
    · exact allQueriesSatisfy_bind (allQueries_ofFnInOrder _ _ fun _ => keyFSafe _ _ _)
        fun _ => allQueriesSatisfy_pure _ _

private theorem bottomSafe (pub : HeldPublic C) (st : SignState C) (b) :
    AllQueriesSatisfy (signBottomOnce (H (C := C) aes).lanes D pub st b) safe := by
  unfold signBottomOnce
  split
  · exact allQueriesSatisfy_pure _ _
  · split
    · refine allQueriesSatisfy_bind (topSignSafe aes D _ _ _ _ _) fun sig => ?_
      rcases sig with _ | ⟨_, _⟩
      · simp only [pure_bind]
        exact allQueriesSatisfy_pure _ _
      · simp only [pure_bind]
        exact allQueriesSatisfy_bind (keyFSafe _ _ _) fun _ =>
          allQueriesSatisfy_bind (allQueries_treePath (publicStepHash (C := C) (H (C := C) aes).lanes) (fun x _ => publicSafe aes x) _ _ _ _)
            fun _ => allQueriesSatisfy_pure _ _
    · exact allQueriesSatisfy_pure _ _

private theorem roundSafe (i : C.Party) (J : C.Quorum) (p : PublicParam) (c : Digest)
    (e : LeafIndex) (m : Message) (parts : C.Party → Digest) :
    AllQueriesSatisfy (keyedRound2 (H (C := C) aes).lanes i J p c e m parts) safe := by
  unfold keyedRound2
  refine allQueriesSatisfy_bind (evalSafe _ _ _ _) fun _ =>
    allQueriesSatisfy_bind (allQueries_signCodeword (publicStepHash (C := C) (H (C := C) aes).lanes) (fun x _ => publicSafe aes x) _ _ _ _ _) fun r => ?_
  rcases r with _ | ⟨_, x⟩
  · exact allQueriesSatisfy_pure _ _
  · refine allQueriesSatisfy_bind (allQueries_ofFnInOrder _ _ fun _ => ?_) fun _ => allQueriesSatisfy_pure _ _
    split
    · exact allQueries_map _ (evalSafe _ _ _ _)
    · exact allQueriesSatisfy_pure _ _

private theorem requestSafe (pub : HeldPublic C) (st : SignState C) (r : Tsig.Request C) :
    AllQueriesSatisfy (signRequestAnswer (H (C := C) aes).lanes D pub st r) safe := by
  cases r <;> simp only [signRequestAnswer]
  · exact allQueriesSatisfy_pure _ _
  · exact bottomSafe aes D _ _ _
  · split
    · exact allQueriesSatisfy_pure _ _
    · exact allQueriesSatisfy_bind (evalSafe _ _ _ _) fun _ => allQueriesSatisfy_pure _ _
  · split
    · exact allQueriesSatisfy_pure _ _
    · split
      · exact allQueriesSatisfy_pure _ _
      · refine allQueriesSatisfy_bind (bottomSafe aes D _ _ _) fun r => ?_
        rcases r with ⟨_ | ⟨_, _⟩, _⟩
        · exact allQueriesSatisfy_pure _ _
        · exact allQueriesSatisfy_bind (roundSafe aes _ _ _ _ _ _ _) fun _ => allQueriesSatisfy_pure _ _

private theorem topSafe (pub : HeldPublic C) (st : SignState C) (r : TopRequest C) :
    AllQueriesSatisfy (topRequestAnswer (H (C := C) aes).lanes D pub st r) safe := by
  cases r <;> simp only [topRequestAnswer]
  · split
    · exact allQueriesSatisfy_pure _ _
    · refine allQueriesSatisfy_bind (bottomSafe aes D _ _ _) fun r => ?_
      rcases r with ⟨_ | ⟨_, _⟩, _⟩
      · exact allQueriesSatisfy_pure _ _
      · exact allQueriesSatisfy_bind (evalSafe _ _ _ _) fun _ => allQueriesSatisfy_pure _ _
  · split
    · exact allQueriesSatisfy_pure _ _
    · split
      · refine allQueriesSatisfy_bind (bottomSafe aes D _ _ _) fun r => ?_
        rcases r with ⟨_ | ⟨_, _⟩, _⟩
        · exact allQueriesSatisfy_pure _ _
        · refine allQueriesSatisfy_bind (allQueries_topSignRound2 (publicStepHash (C := C) (H (C := C) aes).lanes) (fun x _ => publicSafe aes x)
            _ (fun _ => evalSafe _ _ _ _) _ (fun _ => allQueries_topCodeword (publicStepHash (C := C) (H (C := C) aes).lanes)
              (fun x _ => publicSafe aes x) _ _ _ _) _ _ _ _ _ _) fun _ => allQueriesSatisfy_pure _ _
      · exact allQueriesSatisfy_pure _ _

private theorem testSafe (pub : HeldPublic C) (st : SignState C) (forgery : Tsig.Forgery) :
    AllQueriesSatisfy (signTest (H (C := C) aes).lanes D pub st forgery) safe := by
  unfold signTest
  split
  · refine allQueriesSatisfy_bind (liftSafe _ (allQueries_verifyWith _ (fun x _ => lanesSafe aes x)
      _ _ _)) fun _ => ?_
    dsimp only
    split
    · exact allQueriesSatisfy_pure _ _
    · refine allQueriesSatisfy_bind (bottomSafe aes D _ _ _) fun r => ?_
      rcases r with ⟨_ | ⟨_, _⟩, _⟩
      · exact allQueriesSatisfy_pure _ _
      · refine allQueriesSatisfy_bind (allQueries_otsSign _ (fun x _ => publicSafe aes x)
          _ _ (prfSafe aes D _) _ _ _) fun ots => ?_
        rcases ots with _ | ⟨_, _⟩
        · exact allQueriesSatisfy_pure _ _
        · exact allQueriesSatisfy_bind (allQueries_treePath (publicStepHash (C := C) (H (C := C) aes).lanes) (fun x _ => publicSafe aes x)
            _ _ _ _) fun _ => allQueriesSatisfy_pure _ _
  · exact allQueriesSatisfy_pure _ _

/-- Signing requests, top sessions and the forgery test call no cell of the seed generation. -/
theorem signOracle_seedGenFree (held : Held C) (st : SignState C) (q : SignQuery C) :
    IsQueryBoundP ((signOracle (romHash C aes).toHash D).answer held st q)
      (HashCounted (SeedGenCell C)) 0 := by
  have h : AllQueriesSatisfy ((signAux (H (C := C) aes).lanes D).answer held.public st q) safe := by
    cases q with
    | request r => exact allQueriesSatisfy_bind (requestSafe aes D _ _ _) fun _ => allQueriesSatisfy_pure _ _
    | top r => exact topSafe aes D _ _ _
    | test forgery => exact allQueriesSatisfy_bind (testSafe aes D _ _ _) fun _ => allQueriesSatisfy_pure _ _
  have hc : AllQueriesSatisfy ((signOracle (romHash C aes).toHash D).answer held st q)
      (fun t => ¬ HashCounted (SeedGenCell C) t) := by
    refine AllQueriesSatisfy.simulateQ h fun t ht => ?_
    rcases t with (n | x) | (⟨i, T, x⟩ | ⟨i, j, x, msg, J⟩)
    · exact (allQueriesSatisfy_query_iff _ _).2 id
    · exact (allQueriesSatisfy_query_iff _ _).2 ht
    · simp only [keyImpl]
      split
      · exact (romHash_prf_noSetupCall _ _).mono (fun t h => by
          cases t with
          | inl n => exact id
          | inr x => exact fun hx => h (exists_setupBytes_of_seedGenCell hx))
      · exact allQueriesSatisfy_pure _ _
    · simp only [keyImpl]
      split
      · exact (romHash_mask_noSetupCall _ _ _ _).mono (fun t h => by
          cases t with
          | inl n => exact id
          | inr x => exact fun hx => h (exists_setupBytes_of_seedGenCell hx))
      · exact allQueriesSatisfy_pure _ _
  simpa only [not_not] using (isQueryBoundP_zero_iff _ _).2 hc

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing.QueryCount
