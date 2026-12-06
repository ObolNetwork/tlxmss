module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.EchoCells

/-!
# The two rounds at the table of the run

An honest operator that keeps keys compares its echo with every honest sender, including a sender
that aborts at its own final comparison.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing.Echo

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable Set.monad
attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS sampleSeeds samplePairKeys

variable {C : Committee} {E : Type} (aes : Aes) (D : Coalition C)

/-- The derived parameter, term seeds and pair keys before the operator stores them. -/
abbrev RawKeys (C : Committee) := Seed × (C.Term → Seed) × (C.Party → Seed)
/-- The honest parts and the corrupt parts extracted from the log and the sent commitments, for
each receiver. -/
def views (parts : C.Party → Parts C) (s : TableState C)
    (sent : C.Party → C.Party → Option (Msg E)) : C.Party → C.Party → Parts C :=
  mixView D (logView s.log sent) parts

/-- Reading the actual run through its final cache keeps each honest answer (the
`run_cacheAnswer` replay of the byte world). -/
theorem rounds_cached (A : NetAdversary (StreamWorld HashSpec C) C E) (fuel : ℕ)
    (state : A.State) (steps : C.Party → LocalStep C E) (s : TableState C)
    (cache : HashSpec.QueryCache) :
    ∀ z ∈ support ((simulateQ HashSpec.romImpl
      ((executeRounds (byteWorld (C := C) aes).roles D A fuel state steps).run s)).run cache),
      z.1.1 ∈ executeRounds (publicRoles.through (cacheAnswer (tableWorld z.2 z.1.2).1))
        D A fuel state steps := by
  intro z hz
  let Y := executeRounds (univRoles C) D A fuel state steps
  have hw := coupleProgrammed_run_tableWorld_roles aes Y s cache
  unfold Y at hw
  rw [coupleProgrammed_simulateQ_worldImpl_add] at hw
  simp only [ThresholdLeanXmss.Dkg.simulateQ_executeRounds, univRoles_through_roles,
    univRoles_through_public] at hw
  have hmem : (z.1.1, tableWorld z.2 z.1.2) ∈ support
      ((simulateQ worldImpl (executeRounds publicRoles D A fuel state steps)).run (tableWorld cache s)) :=
    by rw [ThresholdLeanXmss.Dkg.simulateQ_executeRounds, ← hw, support_map]; exact ⟨z, hz, rfl⟩
  have h := run_cacheAnswer _ _ _ hmem _ le_rfl
  rwa [ThresholdLeanXmss.Dkg.simulateQ_executeRounds] at h

private theorem open_cached (c : HashSpec.QueryCache) (i : C.Party) (own : Parts C)
    (committed revealed : Mail C E) {opens : List Seed}
    (hop : opens ∈ simulateQ (cacheAnswer c)
      (openQueries ((byteWorld (C := C) aes).emulatedHash D) .seedGen i revealed))
    (hc : ThresholdLeanXmss.Dkg.openCheck .seedGen i own committed revealed opens) :
    CoupleOpenOpened i committed revealed c := by
  intro j hj
  have hm := mem_mapM_getD c _ C.parties opens hop j.val (by simp [Committee.parties]) zeroSeed
  rw [parties_getElem] at hm
  obtain ⟨v, hv, hval⟩ := mem_liftStreams_query c _ _ hm
  exact ⟨v, hv, (congrArg (fun x => [x]) hval).trans (hc j hj).2⟩

private def waiting (i : C.Party) (k : RawKeys C) (shared : List Seed) : LocalStep C E :=
  .wait (echoOutbox .seedGen i k shared) (exchangeResume fun received =>
    require (echoCheck .seedGen i k shared received) >>= fun _ => coupleOpenKeys k)

private theorem reveal_next (c : HashSpec.QueryCache) {i : C.Party} {s s' : LocalStep C E}
    (inbox committed : Mail C E) (own : Parts C) (hs : CoupleOpenRevealStage aes D i own committed s)
    (hn : NextIn c inbox s s') :
    s' = .done none ∨ (C.parties.any fun j => Msg.isAbort (inbox j)) = false ∧
      CoupleOpenOpened i committed inbox c ∧
      ∃ k ∈ simulateQ (cacheAnswer c) (deriveKeys ((byteWorld (C := C) aes).emulatedHash D)
          .seedGen i (setupView .seedGen i own inbox)),
        ∃ sh ∈ simulateQ (cacheAnswer c) (sharedQueries ((byteWorld (C := C) aes).emulatedHash D)
          .seedGen i k), s' = waiting i k sh := by
  rcases hs with rfl | rfl
  · exact .inl hn
  change s' ∈ simulateQ (cacheAnswer c) (advance _) at hn
  unfold exchangeResume at hn
  split_ifs at hn with ha
  · rw [coupleOpen_advance_pure, simulateQ_pure, mem_setPure] at hn
    exact .inl hn
  rw [advance_setupRest, simulateQ_bind] at hn
  obtain ⟨opens, ho, hn⟩ := mem_setBind.1 hn
  split_ifs at hn with hc
  · rw [simulateQ_bind] at hn
    obtain ⟨k, hk, hn⟩ := mem_setBind.1 hn
    rw [simulateQ_bind] at hn
    obtain ⟨sh, hsh, hs⟩ := mem_setBind.1 hn
    rw [simulateQ_pure, mem_setPure] at hs
    exact .inr ⟨by simpa only [Bool.not_eq_true] using ha,
      open_cached aes D c i own committed inbox ho hc, k, hk, sh, hsh, hs⟩
  · rw [simulateQ_pure, mem_setPure] at hn
    exact .inl hn

private theorem waiting_out (c : HashSpec.QueryCache) {i : C.Party} {k : RawKeys C}
    {sh : List Seed} {s' : LocalStep C E} {inbox : Mail C E}
    (hn : NextIn c inbox (waiting i k sh) s') {out : Tsig.Keys C} (ho : s'.output = some out) :
    out = Mpc.keysOf k ∧ echoCheck .seedGen i k sh inbox := by
  change s' ∈ simulateQ (cacheAnswer c) (advance _) at hn
  unfold exchangeResume at hn
  split_ifs at hn
  · rw [coupleOpen_advance_pure, simulateQ_pure, mem_setPure] at hn
    subst hn
    cases ho
  rw [advance_require_bind] at hn
  split_ifs at hn with hc
  · have hp : advance (coupleOpenKeys (E := E) k).run = pure (.done (some (Mpc.keysOf k))) := rfl
    rw [hp, simulateQ_pure, mem_setPure] at hn
    subst hn
    exact ⟨(Option.some.inj ho).symm, hc⟩
  · rw [simulateQ_pure, mem_setPure] at hn
    subst hn
    cases ho

/-- **Keys and echoes from an honest view**. The sender derives its keys from its extracted
view and hashes the shared-term lists with those keys. -/
def Computed (c : HashSpec.QueryCache) (view : C.Party → C.Party → Parts C) (i : C.Party)
    (k : RawKeys C) (sh : List Seed) : Prop :=
  k ∈ simulateQ (cacheAnswer c) (deriveKeys ((byteWorld (C := C) aes).emulatedHash D)
    .seedGen i (view i)) ∧
  sh ∈ simulateQ (cacheAnswer c) (sharedQueries ((byteWorld (C := C) aes).emulatedHash D)
    .seedGen i k)

private theorem computed_round (c : HashSpec.QueryCache) (before after : TableState C)
    (hc : ∀ q : SetupQuery C, c (setupBytes q) = after.table (setupBytes q))
    (A : NetAdversary (StreamWorld HashSpec C) C E) (state : A.State) (steps : C.Party → LocalStep C E)
    (parts : C.Party → Parts C) (sent : C.Party → C.Party → Option (Msg E))
    (hs : ∀ i, i ∉ D.1 → ∃ committed, (∀ j ∈ D.1, committed j = sent j i) ∧
      CoupleOpenRevealStage aes D i (parts i) committed (steps i))
    (hlate : ¬ CoupleOpenLateHit D before.table sent after.table) (hext : CoupleOpenExtends before after)
    (hlog : CoupleOpenCommitLogged D before) (htwo : ¬ TwoOpenings C before.log)
    {y} (hy : y ∈ stepRound (publicRoles.through (cacheAnswer c)) D A state steps)
    (i : C.Party) (hi : i ∉ D.1) :
    y.2.1 i = .done none ∨ ∃ k sh, Computed aes D c (views D parts before sent) i k sh ∧
      y.2.1 i = waiting i k sh := by
  obtain ⟨com, hcom, hstage⟩ := hs i hi
  have hn := mem_stepRound c D A state steps y hy i hi
  rcases reveal_next aes D c _ com (parts i) hstage hn with hd | ⟨hna, hop, k, hk, sh, hsh, hw⟩
  · exact .inl hd
  right
  let ib := roundInbox D y.2.2 steps i
  have hopen : CoupleOpenOpened i com ib after.table := by
    intro j hj
    obtain ⟨v, hv, he⟩ := hop j hj
    exact ⟨v, (hc (.commit .seedGen j i _)).symm.trans hv, he⟩
  have hhon : ∀ j, j ∉ D.1 → j ≠ i → ib j = some (.hashes (revealTo .seedGen (parts j) j i)) := by
    intro j hj hji
    obtain ⟨_, -, hd | hw⟩ := hs j hj
    · have hn := List.any_eq_false.1 hna j (List.mem_finRange j)
      simp [roundInbox, hj, hd, Step.delivered, Msg.isAbort] at hn
    · simp [ib, roundInbox, hj, hw, Step.delivered, revealOutbox, Ne.symm hji]
  have hcor := coupleOpen_setupView_eq_extract aes D sent i hi (parts i) com ib hcom hopen
    hlate hext hlog htwo
  have he := coupleOpen_deriveKeys_setupView aes D parts i hi ib (views D parts before sent i)
    (fun j hj => by simp [views, mixView, hj]) hhon
    (fun j hj => by rw [hcor j hj]; simp [views, mixView, hj]; rfl)
  refine ⟨k, sh, ⟨?_, hsh⟩, hw⟩
  rwa [← he]

/-- A receiver that keeps keys checked each honest sender's echo on the extracted views. The
sender can abort in its own final comparison. -/
theorem compared (c : HashSpec.QueryCache) (before after : TableState C)
    (hc : ∀ q : SetupQuery C, c (setupBytes q) = after.table (setupBytes q))
    (A : NetAdversary (StreamWorld HashSpec C) C E) (state : A.State) (steps : C.Party → LocalStep C E)
    (parts : C.Party → Parts C) (sent : C.Party → C.Party → Option (Msg E))
    (hs : ∀ i, i ∉ D.1 → ∃ committed, (∀ j ∈ D.1, committed j = sent j i) ∧
      CoupleOpenRevealStage aes D i (parts i) committed (steps i))
    (hlate : ¬ CoupleOpenLateHit D before.table sent after.table) (hext : CoupleOpenExtends before after)
    (hlog : CoupleOpenCommitLogged D before) (htwo : ¬ TwoOpenings C before.log)
    {r} (hr : r ∈ executeRounds (publicRoles.through (cacheAnswer c)) D A (setupRounds - 1) state steps)
    {i : C.Party} (hi : i ∉ D.1) {out : Tsig.Keys C} (ho : r.2 i = some out) :
    ∃ k sh, Computed aes D c (views D parts before sent) i k sh ∧ out = Mpc.keysOf k ∧
      ∀ j, j ∉ D.1 → ∃ k' sh', Computed aes D c (views D parts before sent) j k' sh' ∧
        k'.1 = k.1 ∧ sh'.getD i.val zeroSeed = sh.getD j.val zeroSeed := by
  rcases mem_executeRounds_succ c D A 1 state steps r hr with ⟨-, rfl⟩ | ⟨y, hy, hr⟩
  · obtain ⟨_, -, h | h⟩ := hs i hi <;> simp [h, Step.output] at ho
  have comp := computed_round aes D c before after hc A state steps parts sent hs hlate hext hlog htwo hy
  rcases mem_executeRounds_succ c D A 0 y.1 y.2.1 r hr with ⟨-, rfl⟩ | ⟨z, hz, hr⟩
  · rcases comp i hi with hd | ⟨k, sh, -, hd⟩ <;> simp [hd, waiting, Step.output] at ho
  rw [mem_executeRounds_zero c D A z.1 z.2.1 r hr] at ho
  change (z.2.1 i).output = some out at ho
  have hn := mem_stepRound c D A _ _ z hz i hi
  rcases comp i hi with hd | ⟨k, sh, hcomp, hw⟩
  · rw [hd] at hn
    change z.2.1 i = .done none at hn
    simp [hn, Step.output] at ho
  rw [hw] at hn
  obtain ⟨hout, hcheck⟩ := waiting_out c hn ho
  refine ⟨k, sh, hcomp, hout, fun j hj => ?_⟩
  by_cases hji : j = i
  · subst j
    exact ⟨k, sh, hcomp, rfl, rfl⟩
  have he := hcheck j hji
  rcases comp j hj with hd | ⟨k', sh', hcomp', hw'⟩
  · simp [roundInbox, hj, hd, Step.delivered, Msg.hashesOf, ThresholdLeanXmss.Dkg.echoOf] at he
  · refine ⟨k', sh', hcomp', ?_⟩
    simpa [roundInbox, hj, hw', waiting, Step.delivered, echoOutbox, Ne.symm hji, Msg.hashesOf,
      ThresholdLeanXmss.Dkg.echoOf] using he

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing.Echo
