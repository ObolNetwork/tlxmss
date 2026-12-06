module

public import ThresholdLeanXmssTest.Dkg.SoloTree
public import ThresholdLeanXmssTest.Dkg.SeedLive
public import ThresholdLeanXmssTest.Dkg.Clear
public import ThresholdLeanXmssDkg.Proofs.ReductionBudget.Run

/-!
# Forwarded calls of the first singleton ceremony

Both evaluations complete.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing.QueryCount

open ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg EthLib.Cryptography EthLib.Cryptography.Xmss
open EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable
attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS treeGen genKinds sampleSeeds samplePairKeys

variable {E : Type} [Field E] [Algebra Bit E] (aes : Aes) (K : Constants single E)
  (data : Dealt single) (seeds : single.Term → Seed) (keys : single.Party → Option (Tsig.Keys single))
abbrev OneCeremonyQueries.W := worldCharge single

open OneCeremonyQueries (W)
abbrev OneCeremonyQueries.R := (byteWorld (C := single) aes).roles

open OneCeremonyQueries (R)
abbrev OneCeremonyQueries.H := (byteWorld (C := single) aes).emulatedHash noCoalition

open OneCeremonyQueries (H)
abbrev OneCeremonyQueries.net (E : Type) := liftNet (honestNet : NetAdversary HashSpec single E)

open OneCeremonyQueries (net)
abbrev OneCeremonyQueries.pass := genPoints + (2 * 2 ^ LAYER_HEIGHT - 1)

open OneCeremonyQueries (pass)
abbrev OneCeremonyQueries.prog := forgerParties (byteWorld aes) noCoalition K testCircuits testSettings data seeds keys

open OneCeremonyQueries (prog)
abbrev OneCeremonyQueries.vote (key : Tsig.Keys single) (g : GenTree) := genVote (H aes) key.publicParam .top g

open OneCeremonyQueries (vote)
abbrev OneCeremonyQueries.St (E : Type) := CeremonyState single (net E).State Unit

open OneCeremonyQueries (St)

attribute [local irreducible] genLeak Program.clear emulatedCeremonyParty testCircuits testSettings

private theorem genericShape {C : Committee} (D : Coalition C) (k0 : Constants C E)
    (circuits : RowCircuits) (settings : Settings) (data : Dealt C) (seeds : C.Term → Seed)
    (keys : C.Party → Option (Tsig.Keys C)) (session : ℕ) (tree : Tree) (out : GenTree)
    (hd : data.tree tree = some out) (ps) (hp : ps ∈ support
      (forgerParties (byteWorld aes) D k0 circuits settings data seeds keys session tree)) :
    ∃ shifts, ps = fun i => emulatedCeremonyParty ((byteWorld aes).emulatedHash D) k0 circuits settings
      D shifts session i (keys i) tree := by
  rw [forgerParties_of_some aes D k0 circuits settings data seeds keys session tree hd] at hp
  exact exists_shifts_of_mem_support_clear aes D k0 circuits settings out keys session tree _ hp

private theorem genericMake {C : Committee} (D : Coalition C) (k0 : Constants C E)
    (circuits : RowCircuits) (settings : Settings) (hsize : 0 < settings.batchSize)
    (data : Dealt C) (seeds : C.Term → Seed) (keys : C.Party → Option (Tsig.Keys C))
    (session : ℕ) (tree : Tree) (out : GenTree) (hd : data.tree tree = some out) :
    Tracks (worldCharge C) (forgerParties (byteWorld aes) D k0 circuits settings data seeds keys session tree)
      fun ps k => k = genPoints * C.terms.length + (2 * 2 ^ LAYER_HEIGHT - 1) ∧
        ∃ shifts, ps = fun i => emulatedCeremonyParty ((byteWorld aes).emulatedHash D)
          k0 circuits settings D shifts session i (keys i) tree := by
  have cert : ExactCalls (worldCharge C)
      (forgerParties (byteWorld aes) D k0 circuits settings data seeds keys session tree)
      (genPoints * C.terms.length + (2 * 2 ^ LAYER_HEIGHT - 1)) := by
    rw [forgerParties,hd]
    exact simulatedParties_exact aes D seeds circuits tree k0 settings hsize out keys session
  intro path
  exact ⟨cert path, genericShape aes D k0 circuits settings data seeds keys session tree out hd _
    (Tracks.output_mem _ path)⟩
private theorem makeParties (session : ℕ) :
    Tracks W (prog aes K data seeds keys session .top) fun ps k =>
      k = pass ∧ ∃ shifts, ps = fun i => emulatedCeremonyParty (H aes) K testCircuits testSettings
        noCoalition shifts session i (keys i) .top := by
  have h := genericMake aes noCoalition K testCircuits testSettings
    (show 0 < testSettings.batchSize from by simpa only [testSettings] using size_pos) data seeds keys session .top data.top rfl
  simpa only [single_terms,Nat.mul_one] using h

private theorem raw_eq {C : Committee} {ι : Type} {hs : OracleSpec ι} {E : Type}
    {m : Type → Type} [Monad m] [LawfulMonad m] (ro : Roles hs m)
    (hash : Hash C (OracleComp (unifSpec + hs))) (D : Coalition C) (circuits : RowCircuits)
    (settings : Settings) (program : ℕ → Tree → OracleComp (unifSpec + hs) (C.Party → PartyM hs C E RealSpec GenTree))
    (A : NetAdversary hs C E) (s : CeremonyState C A.State Unit) (hs : s.held.kept.length < 1) :
    (ceremonyRequest ro hash circuits settings D 1 program noBaseMonitor.tree A .top).run s = (do
        let parties ← ro.honest (program (sessionOf .top (attemptsOf .top s.held.kept)) .top)
        let (st, outputs) ← executePhase ro D A (baseTreeFuel C circuits settings) s.adversary parties
        let bad ← ro.honest (noBaseMonitor.tree s.held.keys .top outputs)
        let (state,ok) ← voteRound ro D A st (fun i => (outputs i).bind (fun t =>
          (s.held.keys i).map fun key => genVote hash key.publicParam .top t))
        let kept := committed ok outputs
        pure (kept, { s with
          adversary := state
          held := ⟨s.held.keys,(.top,kept)::s.held.kept⟩
          flag := s.flag || bad || split D kept })) := by
  simp only [ceremonyRequest, StateT.run_bind, StateT.run_get, pure_bind, hs, ite_true,
    StateT.run_lift, StateT.run_set, StateT.run_pure, bind_assoc]

private theorem raw (s : St E) (tbl : TableState single) (key heldKey : Tsig.Keys single)
    (hk : keys onlyOperator = some key) (hh : s.held.keys onlyOperator = some heldKey)
    (hs : s.held.kept.length < 1) :
    ExactCalls byteCharge
      (((ceremonyRequest (R aes) (H aes) testCircuits testSettings noCoalition 1
        (prog aes K data seeds keys) noBaseMonitor.tree (net E) .top).run s).run tbl)
      (pass + pass + 2 ^ LAYER_HEIGHT) := by
  rw [raw_eq _ _ _ _ _ _ _ s hs]
  simp only [StateT.run_bind,StateT.run_pure]
  refine Tracks.bind (honestTracks_table aes _ _ (makeParties aes K data seeds keys _) tbl) ?_
  rintro ⟨_,t⟩ _ ⟨rfl,shifts,rfl⟩
  have localCert := party_top_exact aes K shifts (sessionOf .top (attemptsOf .top s.held.kept)) key
  refine Tracks.bind (executePhase_single (R aes) (honestTracks_table aes) (net E) (silent_round aes E)
    stream_answers _ s.adversary t _ (by dsimp only; rw [hk]; exact localCert) (fixture_fuel single)) ?_
  rintro ⟨⟨st,outputs⟩,t'⟩ _ ⟨g,hg,rfl,_⟩
  refine Tracks.bind (show ExactCalls byteCharge _ 0 from tracks_pure _ rfl) ?_
  rintro ⟨bad,t''⟩ _ rfl
  refine Tracks.bind (vote_single (R aes) (honestTracks_table aes) (net E) (silent_round aes E)
    t'' st _ (vote aes heldKey g) (by rw [hg,hh]; rfl) _ (topVote_exact aes noCoalition _ _)) ?_
  rintro ⟨⟨_,_⟩,_⟩ _ ⟨_,rfl⟩
  exact tracks_pure _ (by simp [OneCeremonyQueries.pass,Nat.add_assoc])

/-- The first top request forwards both complete passes and the singleton vote, for any live keys. -/
theorem request_exact (s : St E) (tbl : TableState single) (key heldKey : Tsig.Keys single)
    (hk : keys onlyOperator = some key) (hh : s.held.keys onlyOperator = some heldKey)
    (hs : s.held.kept.length < 1) :
    ExactCalls byteCharge
      (((forgerCeremonyRequest (byteWorld aes) noCoalition K testCircuits testSettings 1 data seeds
        keys (net E) .top).run s).run tbl) 23265278 := by
  rw [forgerCeremonyRequest_eq_with]
  unfold forgerCeremonyWith
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  refine Tracks.bind (raw aes K data seeds keys s tbl key heldKey hk hh hs) ?_
  rintro ⟨⟨kept,state⟩,t⟩ _ rfl
  simp only [Dealt.tree, hs, ite_true, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
  exact tracks_pure _ (by unfold OneCeremonyQueries.pass genPoints LAYER_HEIGHT; decide)

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing.QueryCount
