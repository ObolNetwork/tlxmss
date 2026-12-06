module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.IdealCount

/-!
# Seed-generation cells during delivery of a tree

A request below the ceremony limit spends the network rounds of the ceremony and its vote.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing.QueryCount

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable
attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS sampleSeeds samplePairKeys

variable {C : Committee} {E : Type} (aes : Aes) (D : Coalition C)
variable [Field E] [Algebra Bit E] (K : Constants C E) (circuits : RowCircuits) (settings : Settings)

/-- Stream-world queries that count as seed generation cell queries during delivery. -/
abbrev CeremonyQueries.counted := WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C)

open CeremonyQueries (counted)

private theorem dealerFree (p : PublicParam) (seeds : C.Term → Seed) (tree : Tree) :
    IsQueryBoundP (dealerTree ((byteWorld (C := C) aes).emulatedHash D).toHash p seeds tree) counted 0 := by
  rw [show (byteWorld (C := C) aes).emulatedHash D = hiddenHash (romHash C aes) D from rfl, dealerTree_hiddenHash]
  exact liftStreams_seedGen_of_noSetupCall (dealerTree_noSetupCall p seeds tree)

variable (dealer seeds : C.Term → Seed) (keys : C.Party → Option (Tsig.Keys C))

private abbrev CeremonyQueries.parties := dealerCeremonyParties ((byteWorld (C := C) aes).emulatedHash D) K circuits settings D dealer seeds keys

open CeremonyQueries (parties)

private theorem partiesFree (session : ℕ) (tree : Tree) :
    IsQueryBoundP (parties aes D K circuits settings dealer seeds keys session tree) counted 0 := by
  unfold parties dealerCeremonyParties simulatedCeremonyParties Program.clear
  exact isQueryBoundP_bind_zero _ _ (dealerFree aes D _ _ _) fun _ =>
    isQueryBoundP_bind_zero _ _ (clearFrom_seedGenFree aes D _ none _ _) fun _ => isQueryBoundP_pure _ _ _

attribute [local irreducible] dealerTree treeGen Program.clear emulatedCeremonyParty genLeak

private theorem bindPureOutputs {κ α β γ δ : Type} {spec : OracleSpec κ}
    (x : OracleComp spec α) (y : α → OracleComp spec β)
    (f : α → β → γ) (g : γ → δ) (Q : δ → Prop) (h : ∀ a b, Q (g (f a b))) :
    ∀ z ∈ support (x >>= fun a => y a >>= fun b => pure (f a b)), Q (g z) := by
  intro z hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨a, -, hz⟩ := hz
  obtain ⟨b, he⟩ := exists_eq_of_mem_support_bind_pure (y a) (f a) hz
  rw [he]
  exact h a b

private theorem partyFree (session : ℕ) (tree : Tree)
    (ps : C.Party → PartyM (StreamWorld HashSpec C) C E RealSpec GenTree)
    (hp : ps ∈ support (parties aes D K circuits settings dealer seeds keys session tree)) (i : C.Party) :
    IsQueryBoundP (ps i).run (PartyCounted (hs := HashSpec) (C := C) (E := E) (SeedGenCell C)) 0 := by
  let draw := (treeGen (C := C) circuits settings.batchSize (gameParam D keys) tree
    (2 ^ LAYER_HEIGHT)).clear ((byteWorld (C := C) aes).emulatedHash D).toHash seeds ⟨[], none⟩
  let result := fun (top : GenTree) (clear : ClearState GenPub) j =>
    emulatedCeremonyParty ((byteWorld (C := C) aes).emulatedHash D) K circuits settings D (List.zipWith (List.zipWith (· + ·))
      (genLeak settings.batchSize top) (clear.openings.map Prod.fst)) session j (keys j) tree
  exact bindPureOutputs (dealerTree ((byteWorld (C := C) aes).emulatedHash D).toHash (gameParam D keys) dealer tree) (fun _ => draw)
    result (fun r => (r i).run) (fun m => IsQueryBoundP m (PartyCounted (hs := HashSpec)
      (C := C) (E := E) (SeedGenCell C)) 0)
    (fun top clear => emulatedCeremonyParty_seedGenFree aes D K circuits settings _ session i (keys i) tree)
    ps hp

variable (ceremonies : ℕ) (net : NetAdversary (StreamWorld HashSpec C) C E) (step : ℕ)
variable (hr : ∀ state sent, IsQueryBoundP (net.round state sent) counted step)

include hr in
private theorem requestCount {α : Type} (tree : Tree) (s : CeremonyState C net.State α)
    (hlt : s.held.kept.length < ceremonies) :
    IsQueryBoundP ((ceremonyRequest publicRoles ((byteWorld (C := C) aes).emulatedHash D) circuits settings D ceremonies
      (parties aes D K circuits settings dealer seeds keys) noBaseMonitor.tree net tree).run s)
      counted ((baseTreeFuel C circuits settings + 1) * step) := by
  unfold ceremonyRequest
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hlt, ite_true, StateT.run_lift, bind_assoc]
  refine (isQueryBoundP_bind (n := 0) (m := (baseTreeFuel C circuits settings + 1) * step)
    (partiesFree aes D K circuits settings dealer seeds keys _ _) fun ps hp => ?_).mono (by omega)
  refine (isQueryBoundP_bind (n := baseTreeFuel C circuits settings * step) (m := step) ?_
    fun out _ => ?_).mono (by rw [Nat.add_one_mul])
  · simpa using AnySpec.executePhase_bound_steps (WorldCounted (SeedGenCell C)) D net step hr _ _ ps (fun _ => 0)
      fun j _ => partyFree aes D K circuits settings dealer seeds keys _ _ ps hp j
  · refine (isQueryBoundP_bind (p := counted) (n := 0) (m := step) (isQueryBoundP_pure _ _ _)
      fun _ _ => ?_).mono (by omega)
    refine (isQueryBoundP_bind (n := step) (m := 0) (voteRound_bound D net step hr _ _ ?_)
      fun _ _ => ?_).mono (by omega)
    · intro j hashed hj
      obtain ⟨t, -, ht⟩ := Option.bind_eq_some_iff.mp hj
      obtain ⟨k, -, rfl⟩ := Option.map_eq_some_iff.mp ht
      exact genVote_seedGenFree aes D _ _ _
    · simp only [StateT.run_set, StateT.run_pure, pure_bind]
      exact isQueryBoundP_pure _ _ _

include hr in
/-- An admitted request spends only the network budget and adds one kept entry.
A request at the limit is free and keeps the length. -/
theorem delivered_count {α : Type} (tree : Tree) (s : CeremonyState C net.State α) :
    let run := (TreeGeneration.deliveredRequest publicRoles (hiddenHash (romHash C aes) D) circuits settings D
      ceremonies (dealerCeremonyParties (hiddenHash (romHash C aes) D) K circuits settings D dealer
        seeds keys) noBaseMonitor.tree net tree).run s
    IsQueryBoundP run (WorldCounted (hs := HashSpec) (SeedGenCell C))
        (if s.held.kept.length < ceremonies then (baseTreeFuel C circuits settings + 1) * step else 0) ∧
      ∀ p ∈ support run, p.2.held.kept.length = s.held.kept.length +
        (if s.held.kept.length < ceremonies then 1 else 0) := by
  dsimp only
  unfold TreeGeneration.deliveredRequest
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  by_cases h : s.held.kept.length < ceremonies
  · simp only [h, ite_true, StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure, bind_assoc, pure_bind]
    constructor
    · exact (isQueryBoundP_bind (m := 0) (requestCount aes D K circuits settings dealer seeds keys
        ceremonies net step hr tree s h) fun _ _ =>
          isQueryBoundP_bind_zero _ _ (dealerFree aes D _ _ _) fun _ => isQueryBoundP_pure _ _ _).mono
            (by omega)
    · intro p hp
      obtain ⟨q, hq, hp⟩ := (mem_support_bind_iff _ _ _).1 hp
      obtain ⟨_, -, hp⟩ := (mem_support_bind_iff _ _ _).1 hp
      rw [mem_support_pure_iff] at hp
      obtain ⟨held, -⟩ := ceremonyRequest_kept (hiddenHash (romHash C aes) D) circuits settings D
        ceremonies _ _ net tree s h q hq
      simp [hp, held]
  · rw [ceremonyRequest_of_not_lt publicRoles _ _ _ _ _ _ _ _ _ _ h, pure_bind]
    simp only [h, ite_false, StateT.run_pure, Nat.add_zero]
    exact ⟨isQueryBoundP_pure _ _ _, fun p hp => by rw [mem_support_pure_iff] at hp; rw [hp]⟩

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing.QueryCount
