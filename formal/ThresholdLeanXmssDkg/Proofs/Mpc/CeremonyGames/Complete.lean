module

public import ThresholdLeanXmssDkg.Proofs.Mpc.HonestExecution.CompleteFront
public import ThresholdLeanXmssDkg.Proofs.Mpc.CeremonyGames.SeedAgree

/-!
# Completeness of an honest ceremony

In the hidden-stream world, agreeing keys and a successful check give every honest operator the
same tree after the vote. The abort error bounds missing outputs.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}

/-! ## The vote of an honest ceremony passes -/

section Vote

attribute [local instance] Set.monad

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A predicate on all queries holds for the image of a computation. -/
theorem allQueriesSatisfy_map' {κ : Type} {spec : OracleSpec κ} {α β : Type} {P : κ → Prop}
    {oa : OracleComp spec α} (f : α → β) (h : AllQueriesSatisfy oa P) :
    AllQueriesSatisfy (f <$> oa) P := by
  rw [map_eq_bind_pure_comp]
  exact allQueriesSatisfy_bind h fun _ => allQueriesSatisfy_pure _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Computations in index order that satisfy a predicate on all queries satisfy it together. -/
theorem allQueriesSatisfy_hashSigSequenceFin {κ α : Type} {spec : OracleSpec κ} {P : κ → Prop} :
    ∀ {n : ℕ} (X : Fin n → OracleComp spec α), (∀ i, AllQueriesSatisfy (X i) P) →
      AllQueriesSatisfy (HashSig.sequenceFin X) P
  | 0, _, _ => allQueriesSatisfy_pure _ _
  | n + 1, X, h => by
    unfold HashSig.sequenceFin
    exact allQueriesSatisfy_bind (h 0) fun _ => allQueriesSatisfy_bind
      (allQueriesSatisfy_hashSigSequenceFin (fun i : Fin n => X i.succ) fun i => h i.succ)
      fun _ => allQueriesSatisfy_pure _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- With the answers of a cache, a computation with only hash calls has at most one result. -/
private theorem cacheAnswer_unique {α : Type} (c : hs.QueryCache) :
    ∀ (oa : OracleComp (unifSpec + StreamWorld hs C) α), AllQueriesSatisfy oa (IsWorldHash hs C) →
      ∀ a ∈ simulateQ (cacheAnswer c) oa, ∀ b ∈ simulateQ (cacheAnswer c) oa, a = b := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure x =>
    intro _ a ha b hb
    rw [simulateQ_pure, mem_setPure] at ha hb
    rw [ha, hb]
  | query_bind t k ih =>
    intro h a ha b hb
    obtain ⟨ht, hk⟩ := (allQueriesSatisfy_query_bind_iff t k _).1 h
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map] at ha hb
    obtain ⟨u, hu, ha⟩ := mem_setBind.1 ha
    obtain ⟨v, hv, hb⟩ := mem_setBind.1 hb
    rcases t with n | x | x
    · exact ht.elim
    · have e : u = v := Option.some.inj ((hu : c x = some u).symm.trans hv)
      subst e
      exact ih u (hk u) a ha b hb
    · exact ht.elim

/-- In an honest vote where each operator votes the result of one computation with only hash
calls, the vote passes on each path. -/
theorem voteRound_honest_ok (x : OracleComp (unifSpec + StreamWorld hs C) Seed)
    (hx : AllQueriesSatisfy x (IsWorldHash hs C))
    (state : (honestNet : NetAdversary (StreamWorld hs C) C E).State) :
    ∀ (w : World hs C) z, z ∈ support ((simulateQ worldImpl (voteRound publicRoles noCoalition
        (honestNet : NetAdversary (StreamWorld hs C) C E) state fun _ => some x)).run w) →
      z.1.2 = true := by
  intro w z hz
  have hc := run_cacheAnswer _ w z hz z.2.1 le_rfl
  rw [ThresholdLeanXmss.Dkg.simulateQ_voteRound] at hc
  unfold voteRound at hc
  obtain ⟨honest, hhonest, hc⟩ := mem_setBind.1 hc
  obtain ⟨r, -, hc⟩ := mem_setBind.1 hc
  rw [mem_setPure] at hc
  rw [hc]
  have each : ∀ j, honest j ∈ simulateQ (cacheAnswer z.2.1) ((fun h => Msg.hashes [h]) <$> x) := by
    intro j
    have := mem_sequenceFin_set _ honest hhonest j
    simpa [noCoalition, Roles.through, publicRoles] using this
  have same : ∀ j j', honest j = honest j' := fun j j' =>
    cacheAnswer_unique z.2.1 _ (allQueriesSatisfy_map' _ hx) _ (each j) _ (each j')
  have notAbort : ∀ j, honest j ≠ Msg.abort := by
    intro j h
    have hj := each j
    rw [simulateQ_map] at hj
    obtain ⟨y, -, hy⟩ := hj
    rw [h] at hy
    cases hy
  unfold decision
  refine decide_eq_true ?_
  rcases isEmpty_or_nonempty C.Party with hp | ⟨⟨j₀⟩⟩
  · exact ⟨Msg.hashes [], (fun h => by cases h), fun j => (IsEmpty.false j).elim⟩
  · refine ⟨honest j₀, notAbort j₀, fun j => ?_⟩
    simp [broadcast, noCoalition, same j j₀]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The vote after a session in the world with the stream oracle calls only the hash oracles. -/
private theorem MpcFamily.runVote_worldHash (F : MpcFamily C) (aes : Aes) (D : Coalition C)
    (publicParam : PublicParam) (tree : F.Request) (t : F.Out) :
    AllQueriesSatisfy (F.runVote (hiddenHash (romHash C aes) D) publicParam tree t)
      (IsWorldHash HashSpec C) := by
  rw [F.runVote_hiddenHash]
  exact allQueries_liftStreams (F.runVote_hashOnly aes publicParam tree t)

variable {F : MpcFamily C} in
/-- After the phase of an honest ceremony with one output `t` at each operator, on keys with one
parameter, the vote passes and each operator keeps `t`. -/
theorem sessionVote_honest (aes : Aes) (tree : F.Request)
    (s : SessionState F (honestNet : NetAdversary (StreamWorld HashSpec C) C E).State Unit)
    (state : (honestNet : NetAdversary (StreamWorld HashSpec C) C E).State) (t : F.Out)
    (param : PublicParam) (outputs : C.Party → Option F.Out) (houtputs : ∀ i, outputs i = some t)
    (hkeys : ∀ i, ∃ k, s.held.keys i = some k ∧ k.publicParam = param) :
    ∀ w y, y ∈ support ((simulateQ worldImpl ((sessionVote publicRoles
        (hiddenHash (romHash C aes) noCoalition) noCoalition noMonitor
        (honestNet : NetAdversary (StreamWorld HashSpec C) C E) tree s state outputs).run s)).run w) →
      y.1.1 = outputs := by
  intro w y hy
  have hvotes : (fun i => (outputs i).bind fun t' => (s.held.keys i).map fun keys =>
      F.runVote (hiddenHash (romHash C aes) noCoalition) keys.publicParam tree t') =
      fun _ => some (F.runVote (hiddenHash (romHash C aes) noCoalition) param tree t) := by
    funext i
    obtain ⟨k, hk, hp⟩ := hkeys i
    simp [houtputs i, hk, hp]
  rw [sessionVote_run, hvotes] at hy
  simp only [publicRoles, noMonitor, simulateQ_bind, simulateQ_pure, StateT.run_bind,
    StateT.run_pure, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
    exists_prop] at hy
  obtain ⟨b, -, r, hr, rfl⟩ := hy
  have ok := voteRound_honest_ok _ (F.runVote_worldHash aes noCoalition param tree t) _ _ r hr
  simp [ok]

end Vote

/-! ## One ceremony in the world with the hidden streams -/

section Hidden

variable (aes : Aes)

variable (E) in
/-- The honest seed generation in the world with the hidden streams. On each path the vote passes,
each operator has keys, the keys agree and have the shape of `deriveKeys`, and the cache of the
streams does not change. -/
def HonestSeedPhase : Prop :=
  ∀ (w : World HashSpec C) z, z ∈ support ((simulateQ worldImpl
      (seedPhase (hiddenHash (romHash C aes) noCoalition) noCoalition
        (honestNet : NetAdversary (StreamWorld HashSpec C) C E))).run w) →
    z.1.2.2 = true ∧ (∀ i, (z.1.2.1 i).isSome) ∧ seedsDiffer noCoalition z.1.2.1 = false ∧
      KeysShaped noCoalition z.1.2.1 ∧ z.2.2 = w.2

variable (E) in
/-- The honest three rounds of the seed generation in the world with the hidden streams. On each
path each operator has keys, the keys agree and have the shape of `deriveKeys`, and the cache of
the streams does not change. -/
def HonestSeedGen : Prop :=
  ∀ (state : (honestNet : NetAdversary (StreamWorld HashSpec C) C E).State) (w : World HashSpec C) z,
    z ∈ support ((simulateQ worldImpl
      (executePhase publicRoles noCoalition (honestNet : NetAdversary (StreamWorld HashSpec C) C E)
        setupRounds state fun i =>
          (seedGen (hiddenHash (romHash C aes) noCoalition) i :
            PartyM (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C)))).run w) →
    (∀ i, (z.1.2 i).isSome) ∧ seedsDiffer noCoalition z.1.2 = false ∧
      KeysShaped noCoalition z.1.2 ∧ z.2.2 = w.2

/-- A computation with no stream call keeps the cache of the streams. -/
private theorem liftStreams_keeps_streams {β : Type} (oa : OracleComp (unifSpec + HashSpec) β)
    (w : World HashSpec C) :
    ∀ z ∈ support ((simulateQ worldImpl (Dkg.liftStreams (C := C) oa)).run w), z.2.2 = w.2 := by
  intro z hz
  rw [simulateQ_liftStreams] at hz
  simp only [support_map, Set.mem_image] at hz
  obtain ⟨r, _, rfl⟩ := hz
  rfl

/-- The vote of the seed generation calls only the hash oracles. -/
theorem voteSeed_romHash_hashOnly (publicParam : PublicParam) :
    AllQueriesSatisfy ((romHash C aes).voteSeed publicParam) (IsHashOnly HashSpec) :=
  allQueriesSatisfy_map' _ (allQueriesSatisfy_map' _
    ((allQueriesSatisfy_query_bind_iff _ _ _).2 ⟨trivial, fun _ => allQueriesSatisfy_pure _ _⟩))

/-- The honest seed generation passes when its three rounds do, because the vote is on one parameter. -/
theorem honestSeedPhase_of_seedGen (gen : HonestSeedGen (C := C) E aes) :
    HonestSeedPhase (C := C) E aes := by
  intro w z hz
  simp only [seedPhase, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at hz
  obtain ⟨y0, hy0, y1, hy1, y2, hy2, rfl⟩ := hz
  have e0 : y0 = ((), w) := by
    have h := hy0
    simp only [honestNet, simulateQ_pure, StateT.run_pure, support_pure] at h
    exact Set.mem_singleton_iff.1 h
  subst e0
  obtain ⟨hsome, hdiffer, hshaped, hw⟩ := gen _ _ y1 hy1
  have param := publicParam_of_keysAgree hdiffer hshaped
  have hvotes : (fun i => (y1.1.2 i).map fun k =>
      (hiddenHash (romHash C aes) noCoalition).voteSeed k.publicParam) =
      fun _ => some (Dkg.liftStreams (C := C)
        ((romHash C aes).voteSeed (gameParam noCoalition y1.1.2))) := by
    funext i
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (hsome i)
    rw [hk, Option.map_some, param i k (by simp [noCoalition]) hk]
    rfl
  rw [hvotes] at hy2
  refine ⟨voteRound_honest_ok _ (allQueries_liftStreams (voteSeed_romHash_hashOnly aes _)) _ _ _ hy2,
    hsome, hdiffer, hshaped, ?_⟩
  have hlift := voteRound_liftNet (E := E) noCoalition (honestNet : NetAdversary HashSpec C E) y1.1.1
    (fun _ => some ((romHash C aes).voteSeed (gameParam noCoalition y1.1.2)))
  simp only [Option.map_some] at hlift
  have hy2' : y2 ∈ support ((simulateQ worldImpl (voteRound publicRoles noCoalition
      (liftNet (honestNet : NetAdversary HashSpec C E)) y1.1.1 fun _ =>
        some (Dkg.liftStreams (C := C)
          ((romHash C aes).voteSeed (gameParam noCoalition y1.1.2))))).run y1.2) := hy2
  rw [hlift] at hy2'
  exact (liftStreams_keeps_streams _ _ y2 hy2').trans hw

variable [Field E] [Algebra Bit E] (Th : HashInput → HashOutput) (K : Constants C E)
  (F : MpcFamily C) (mode : ReshareMode)

/-- The outputs of the honest run of the seed generation and of one ceremony of `tree` in the world
with the hidden streams. -/
def hiddenSessionOutputs (tree : F.Request) : ProbComp (SessionOutputs F) :=
  (simulateQ worldImpl (honestSession F (hiddenHash (romHash C aes) noCoalition) K mode
    tree)).run' (baseCache Th, ∅)

omit [Field E] [Algebra Bit E] in
/-- The error of `Run.complete_romHash` for a ceremony of `tree` is at most `MpcFamily.abortError`. -/
private theorem completeError_le_treeGenAbortError [Fintype E] (publicParam : PublicParam) (tree : F.Request) :
    Program.sumFrom (fun s i => i.completeError (fun s => Instr.abortError (P := F.Pub) E s .check) s)
        Sym.start (F.program publicParam tree) ≤
      MpcFamily.abortError F E tree := by
  have e : (fun s (i : Instr F.Pub) =>
      i.completeError (fun s => Instr.abortError (P := F.Pub) E s .check) s) =
      fun s i => i.abortError E s := by
    funext s i
    cases i <;> rfl
  rw [e]
  exact Finset.le_sup (f := fun publicParam : PublicParam => Program.abortError E
    (F.program publicParam tree))
    (Finset.mem_univ publicParam)

/-- The phase of an honest ceremony on agreeing keys, in the world with the hidden streams and with
no cached stream input, keeps the completeness invariant except with `MpcFamily.abortError`. -/
theorem sessionPhase_completeInv_le [CharP E 2] [Fintype E]
    (keys : C.Party → Option (Tsig.Keys C)) (hsome : ∀ i, (keys i).isSome)
    (hdiffer : seedsDiffer noCoalition keys = false) (hshaped : KeysShaped noCoalition keys)
    (fresh : C.Term → Seed) (pairs : C.Pair → Seed) (tree : F.Request) (session : ℕ)
    (shifts : List (List Bit)) (state : (honestNet : NetAdversary (StreamWorld HashSpec C) C E).State)
    (w : World HashSpec C) (hw : w.2 = ∅) :
    Pr{let c ← phase worldRoles noCoalition (honestNet : NetAdversary (StreamWorld HashSpec C) C E)
        (F.fuel mode)
        ((sessionRunOf F noCoalition keys fresh pairs tree session shifts).program.run
          (hiddenHash (romHash C aes) noCoalition) K mode)
        ((sessionRunOf F noCoalition keys fresh pairs tree session shifts).startCutOf
          keys state w)}[¬ (sessionRunOf F noCoalition keys fresh pairs tree session
            shifts).CompleteInv (romHash C aes) _
            (sessionRunOf F noCoalition keys fresh pairs tree session shifts).program c] ≤
      MpcFamily.abortError F E tree := by
  set R := sessionRunOf F noCoalition keys fresh pairs tree session shifts with hR
  have agree := sessionRunOf_keysAgree F noCoalition keys hdiffer hshaped
    fresh pairs tree session shifts
  have start : R.startCutOf keys state w = R.startCut R.dealing.seed state w := by
    rw [Run.startCut_eq]
    congr 1
    funext i
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (hsome i)
    rw [hk, agree i k (by simp [sessionRunOf, noCoalition]) hk]
  have inv0 := Run.completeInv_startCut (romHash C aes) R rfl state w
    (fun x hx => by simp [hw] at hx)
  have keeps := Run.complete_romHash K aes mode R
    (sessionRunOf_proper F noCoalition keys fresh pairs tree session shifts) rfl
  have hprog : R.program =
      F.program (gameParam noCoalition keys) tree := by simp only [hR, sessionRunOf]
  have hprefix : ([] : Program F.Pub) ++ R.program <+: R.program := by
    rw [List.nil_append]
  have hfuel : R.program.rounds mode Sym.start ≤ F.fuel mode := by
    rw [hprog]
    exact rounds_le_baseTreeFuel F mode _ tree
  rw [start]
  have h1 := keeps hprefix rfl (liftNet honestNet) rfl _ inv0
    (F.fuel mode) hfuel
  rw [List.nil_append] at h1
  exact h1.trans (completeError_le_treeGenAbortError F _ tree)

variable {F} in
omit [Field E] [Algebra Bit E] in
/-- A value that a computation reads from the cache is a result of the computation. -/
private theorem mem_support_of_settled {α : Type} {w : World HashSpec C}
    {oa : OracleComp (unifSpec + StreamWorld HashSpec C) α} {a : α} (h : Settled w oa a) :
    a ∈ support oa := by
  have h₁ : a ∈ support ((simulateQ worldImpl oa).run' w) := by
    rw [StateT.run'_eq]
    unfold Settled at h
    rw [h]
    simp
  exact support_simulateQ_run'_subset worldImpl oa w h₁

omit [Field E] [Algebra Bit E] in
/-- The clear evaluation of a run of a program of the family never fails. -/
private theorem Run.clearReal_not_failed {F : MpcFamily C} (sep : F.Separated)
    (real : Hash C (OracleComp (unifSpec + HashSpec))) (R : Run C F.Pub) (publicParam : PublicParam)
    (tree : F.Request) (hprog : R.program = F.program publicParam tree) :
    ∀ cs ∈ support (R.clearReal real R.program), cs.failed = false := by
  intro cs h
  unfold Run.clearReal at h
  rw [hprog] at h
  exact sep.not_failed _ _ none publicParam tree _ rfl cs h

omit [Field E] [Algebra Bit E] in
/-- At the end of the phase of an honest ceremony with the completeness invariant, the vote passes
and each operator keeps a tree. -/
private theorem sessionEnd_kept (sep : F.Separated) (keys : C.Party → Option (Tsig.Keys C)) (fresh : C.Term → Seed)
    (pairs : C.Pair → Seed) (tree : F.Request) (session : ℕ) (shifts : List (List Bit))
    (s : SessionState F (honestNet : NetAdversary (StreamWorld HashSpec C) C E).State Unit)
    (hkeys : ∀ i, ∃ k, s.held.keys i = some k ∧ k.publicParam = gameParam noCoalition keys)
    (c : Cut C F.Pub (World HashSpec C) (honestNet : NetAdversary (StreamWorld HashSpec C) C E).State)
    (inv : (sessionRunOf F noCoalition keys fresh pairs tree session shifts).CompleteInv
      (romHash C aes) _ (sessionRunOf F noCoalition keys fresh pairs tree session
        shifts).program c) :
    ∀ y ∈ support ((simulateQ worldImpl ((sessionVote publicRoles
        (hiddenHash (romHash C aes) noCoalition) noCoalition noMonitor
        (honestNet : NetAdversary (StreamWorld HashSpec C) C E) tree s c.1.1
        fun i => (c.1.2 i).map F.outOf).run s)).run c.2), ∀ i, y.1.1 i ≠ none := by
  set R := sessionRunOf F noCoalition keys fresh pairs tree session shifts with hR
  intro y hy i
  obtain ⟨-, sym, -, -, -, cs, settled, hcs⟩ := inv
  have hcs_mem := mem_support_of_settled settled
  have hprog : R.program = F.program (gameParam noCoalition keys) tree := by simp only [hR, sessionRunOf]
  have failed := Run.clearReal_not_failed sep (romHash C aes) R _ tree hprog cs
    hcs_mem
  obtain ⟨⟨live, -⟩, -, -, pubs⟩ := hcs failed
  have houtputs : ∀ j, (c.1.2 j).map F.outOf = some (F.output cs.pub) := by
    intro j
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (live j (by simp [hR, sessionRunOf, noCoalition]))
    simp [ha, MpcFamily.outOf, pubs j a ha]
  rw [sessionVote_honest aes tree s c.1.1 _ _ _ houtputs hkeys c.2 y hy]
  simp only [houtputs i]
  exact Option.some_ne_none _

/-- In the world with the hidden streams, the honest run of the seed generation and of one ceremony
of `tree` leaves an operator with no keys or with no tree with probability at most
`MpcFamily.abortError`, when the honest seed generation passes. -/
private theorem hiddenSession_lacks_le_of_seed [CharP E 2] [Fintype E] (sep : F.Separated) (seed : HonestSeedPhase (C := C) E aes)
 (tree : F.Request) :
    Pr{let r ← hiddenSessionOutputs aes Th K F mode tree}[∃ i,
        (r i).1 = none ∨ (r i).2 = none] ≤
      MpcFamily.abortError F E tree := by
  set hash := hiddenHash (romHash C aes) noCoalition with hhash
  let net : NetAdversary (StreamWorld HashSpec C) C E := honestNet
  let Good : SessionOutputs F → Prop := fun r => ∀ i, (r i).1 ≠ none ∧ (r i).2 ≠ none
  have event : ∀ r : SessionOutputs F, (∃ i, (r i).1 = none ∨ (r i).2 = none) ↔ ¬ Good r :=
    fun r => by simp only [Good, not_forall, not_and_or, not_not]
  have run_eq : hiddenSessionOutputs aes Th K F mode tree =
      (simulateQ worldImpl (seedPhase hash noCoalition net)).run (baseCache Th, ∅) >>= fun z =>
        (simulateQ worldImpl ((sessionRequest (α := Unit) publicRoles hash mode
          noCoalition 1 (localSessionParties fun session i =>
            sessionParty F hash K mode session i (committed z.1.2.2 z.1.2.1 i))
          noMonitor net tree).run
            (seedGenState noCoalition z.1.1 z.1.2.1 z.1.2.2 ()))).run z.2 >>= fun y =>
          pure fun i => (committed z.1.2.2 z.1.2.1 i, y.1.1 i) := by
    unfold hiddenSessionOutputs honestSession
    simp only [simulateQ_bind, simulateQ_pure, StateT.run'_eq, StateT.run_bind, StateT.run_pure,
      map_bind, map_pure]
    rfl
  calc Pr{let r ← hiddenSessionOutputs aes Th K F mode tree}[∃ i,
        (r i).1 = none ∨ (r i).2 = none]
      = Pr{let r ← hiddenSessionOutputs aes Th K F mode tree}[¬ Good r] := by
        congr 1
        congr 1
        funext r
        exact propext (event r)
    _ ≤ 0 + MpcFamily.abortError F E tree := by
        rw [run_eq]
        refine prEvent_bind_not_le (Pa := fun z => z.1.2.2 = true ∧ (∀ i, (z.1.2.1 i).isSome) ∧
          seedsDiffer noCoalition z.1.2.1 = false ∧ KeysShaped noCoalition z.1.2.1 ∧
          z.2.2 = (∅ : (StreamInput C →ₒ Bit).QueryCache)) ?_ ?_
        · exact le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz =>
            not_not.2 (seed _ z hz))
        · rintro ⟨⟨state, keys, ok⟩, w⟩ ⟨hok, hsome, hdiffer, hshaped, hw⟩
          dsimp only at hok hsome hdiffer hshaped hw ⊢
          subst hok
          have hc : committed true keys = keys := funext fun i => by simp [committed]
          simp only [hc]
          have param := publicParam_of_keysAgree hdiffer hshaped
          have hkeys : ∀ i, ∃ k, (seedGenState (F := F) noCoalition state keys true ()).held.keys i
              = some k ∧ k.publicParam = gameParam noCoalition keys := by
            intro i
            obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (hsome i)
            exact ⟨k, by simp [seedGenState, hk], param i k (by simp [noCoalition]) hk⟩
          rw [heldSession_run hash K F mode noCoalition 1 noMonitor net tree
            (seedGenState (F := F) noCoalition state keys true ()) Nat.zero_lt_one w keys hdiffer
            hshaped (fun _ => zeroSeed) (fun _ => zeroSeed) [], bind_assoc]
          refine (prEvent_bind_not_le (ε := MpcFamily.abortError F E tree) (ε' := 0)
            (Pa := fun c => (sessionRunOf F noCoalition keys (fun _ => zeroSeed)
              (fun _ => zeroSeed) tree (F.session tree 0) []).CompleteInv (romHash C aes) _
              (sessionRunOf F noCoalition keys (fun _ => zeroSeed) (fun _ => zeroSeed)
                tree (F.session tree 0) []).program c) ?_ ?_).trans (le_of_eq (add_zero _))
          · exact sessionPhase_completeInv_le aes K F mode keys hsome hdiffer
              hshaped _ _ tree _ [] state w hw
          · intro c inv
            refine le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun r hr => not_not.2 ?_)
            simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
              exists_prop] at hr
            obtain ⟨y, hy, rfl⟩ := hr
            have kept := sessionEnd_kept (sep := sep) aes F keys _ _ tree _ [] _ hkeys c inv y hy
            exact fun i => ⟨by simpa [Option.isSome_iff_ne_none] using hsome i, kept i⟩
    _ = MpcFamily.abortError F E tree := zero_add _

variable {F} in
omit [Field E] [Algebra Bit E] in
/-- The abort error of a program is finite. -/
private theorem abortError_ne_top [Fintype E] {P : Type} :
    ∀ (s : Sym) (p : Program P), Program.sumFrom (fun s i => i.abortError E s) s p ≠ ⊤
  | _, [] => by simp [Program.sumFrom]
  | s, i :: p => by
    rw [Program.sumFrom]
    refine ENNReal.add_ne_top.2 ⟨?_, ?_⟩
    · cases i <;> simp [Instr.abortError]
    · split
      · exact abortError_ne_top _ p
      · simp

omit [Field E] [Algebra Bit E] in
/-- The fixed abort error of a ceremony is finite. -/
theorem MpcFamily.abortError_ne_top [Fintype E] (tree : F.Request) :
    MpcFamily.abortError F E tree ≠ ⊤ := by
  refine lt_top_iff_ne_top.1 ((Finset.sup_lt_iff bot_lt_top).2 fun publicParam _ => ?_)
  exact lt_top_iff_ne_top.2 (ThresholdLeanXmss.Mpc.abortError_ne_top _ _)

/-- **Completeness with hidden streams.** For a separated family under the committee cap, the
fixed error bounds both the probability of missing keys or outputs and the statistical distance of
the honest outputs from the dealer. -/
def MpcCompletenessHidden [Fintype E] : Prop :=
  F.Separated → C.n ≤ 32 → ∀ tree : F.Request,
        (Pr{let r ← hiddenSessionOutputs aes Th K F mode tree}[∃ i,
              (r i).1 = none ∨ (r i).2 = none]).toReal ≤
            mpcCompletenessError F E tree ∧
          letI : MeasurableSpace (SessionOutputs F) := ⊤
          measureTVDist (hiddenSessionOutputs aes Th K F mode tree)
              (dealerSessionOutputs F (C := C) aes Th tree) ≤
            mpcCompletenessError F E tree

/-- The second conjunct of `MpcCompletenessHidden` says that the outputs are within the fixed error of the
dealer in statistical distance. -/
def HiddenSessionNearDealer [Fintype E] : Prop :=
  C.n ≤ 32 → ∀ tree : F.Request,
        letI : MeasurableSpace (SessionOutputs F) := ⊤
        measureTVDist (hiddenSessionOutputs aes Th K F mode tree)
            (dealerSessionOutputs F (C := C) aes Th tree) ≤
          mpcCompletenessError F E tree

/-- `MpcCompletenessHidden` from the honest seed generation and the distance to the dealer. -/
theorem mpcCompletenessHidden_of [Fintype E] (sep : F.Separated) (seed : HonestSeedPhase (C := C) E aes)
    (near : HiddenSessionNearDealer aes Th K F mode) :
    MpcCompletenessHidden aes Th K F mode := by
  intro _ operators tree
  refine ⟨?_, near operators tree⟩
  have : CharP E 2 := charP_of_injective_algebraMap (algebraMap Bit E).injective 2
  have h := hiddenSession_lacks_le_of_seed (sep := sep) aes Th K F mode seed tree
  have collision : 0 ≤ derivedKeyCollision C := by unfold derivedKeyCollision; positivity
  unfold mpcCompletenessError
  exact (ENNReal.toReal_mono (MpcFamily.abortError_ne_top F tree) h).trans
    (le_add_of_nonneg_left collision)

end Hidden

end ThresholdLeanXmss.Mpc
