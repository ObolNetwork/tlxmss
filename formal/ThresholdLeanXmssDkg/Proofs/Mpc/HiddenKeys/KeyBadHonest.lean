module

public import ThresholdLeanXmssDkg.Proofs.Mpc.HiddenKeys.KeyBadNet
public import ThresholdLeanXmssDkg.Proofs.Mpc.CeremonyGames.StreamNatural

/-!
# The flag of the byte world after a phase with no stream

A computation with no stream call has the result and the hash cache of the world of `law`.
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

variable {C : Committee} {E P : Type}

/-! ## The byte world as the world of `law` -/

/-- A call that is no stream. -/
def NoStreamQuery : (unifSpec + StreamWorld HashSpec C).Domain → Prop
  | .inr (.inr _) => False
  | _ => True

/-- With no allowed hidden name, a linked-key query cannot be a stream call. -/
theorem keyQuery_noStream (v0 : KeyName C → Seed) (t : (unifSpec + StreamWorld HashSpec C).Domain)
    (h : KeyQuery (fun _ => False) v0 t) : NoStreamQuery t := by
  rcases t with n | x | x
  · trivial
  · trivial
  · exact h.1

section Flag

variable (aes : Aes)

/-- Without stream calls, the byte world and the ordinary oracle world give the same result and
hash cache. -/
private theorem simulateQ_byteKeyImpl_proj {α : Type} (oa : OracleComp (unifSpec + StreamWorld HashSpec C) α)
    (h : Reach NoStreamQuery (fun _ => True) oa) (s : KeyState C)
    (c : (StreamInput C →ₒ Bit).QueryCache) :
    (fun z => (z.1, z.2.hash)) <$> (simulateQ (byteKeyImpl (C := C) aes) oa).run s =
      (fun z => (z.1, z.2.1)) <$> (simulateQ worldImpl oa).run (s.hash, c) := by
  induction oa using OracleComp.inductionOn generalizing s c with
  | pure a => simp
  | query_bind t k ih =>
    obtain ⟨ht, hk⟩ : NoStreamQuery t ∧ ∀ u, Reach NoStreamQuery (fun _ => True) (k u) := h
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map, StateT.run_bind, map_bind]
    rcases t with n | x | x
    · simp only [byteKeyImpl, worldImpl, StateT.run_lift, bind_assoc, pure_bind]
      exact bind_congr fun u => ih u (hk u) s c
    · simp only [byteKeyImpl, worldImpl, keyHashStep, StateT.run_mk, bind_map_left]
      exact bind_congr fun r => ih r.1 (hk r.1) _ c
    · exact ht.elim

/-- A state with no used key and no cached stream cell has linked keys for each `Hid` and
`val`. -/
private theorem KeyState.Linked.of_none {v0 : KeyName C → Seed} {Hid : KeyName C → Prop}
    {val : KeyName C → Seed} {s : KeyState C} (hs : s.Linked (fun _ => False) v0) :
    s.Linked Hid val :=
  ⟨fun k n h => (hs.used k n h).1.elim, hs.cell, hs.good⟩

/-- The first state of the byte world has linked keys. -/
theorem keyState_init_linked (Th : HashInput → HashOutput) (Hid : KeyName C → Prop)
    (val : KeyName C → Seed) : (KeyState.init (C := C) (baseCache Th)).Linked Hid val := by
  refine ⟨fun k n h => ?_, fun k hk => (hk (baseCache_setupBytes Th (.streamKey k))).elim, rfl⟩
  simp [KeyState.init] at h

/-- If the first phase avoids streams and stream cells, and its successful key test gives
injectively linked keys for the continuation, only a failed test can raise the flag. -/
theorem bad_le_of_linked {α β : Type} (mx : OracleComp (unifSpec + StreamWorld HashSpec C) α)
    (f : α → OracleComp (unifSpec + StreamWorld HashSpec C) β) (v0 : KeyName C → Seed)
    (G : α → Prop) (hmx : Reach (KeyQuery (fun _ => False) v0) (fun _ => True) mx)
    (hf : ∀ x, G x → ∃ (Hid : KeyName C → Prop) (val : KeyName C → Seed),
      (∀ n n', Hid n → Hid n' → val n = val n' → n = n') ∧
        Reach (KeyQuery Hid val) (fun _ => True) (f x))
    (s : KeyState C) (hs : s.Linked (fun _ => False) v0) :
    Pr{let z ← (simulateQ (byteKeyImpl aes) (mx >>= f)).run s}[z.2.bad = true] ≤
      Pr{let z ← (simulateQ (byteKeyImpl aes) mx).run s}[¬ G z.1] := by
  rw [simulateQ_bind, StateT.run_bind]
  refine prEvent_bind_le_prEvent_of_support _ _ _ _ fun z hz hG => ?_
  obtain ⟨Hid, val, hinj, hreach⟩ := hf z.1 (not_not.1 hG)
  have h0 := (simulateQ_byteKeyImpl_linked aes (fun _ => False) v0 (fun _ _ h => h.elim) mx hmx s
    hs z hz).1
  refine prEvent_eq_zero_of_forall_mem_support _ _ fun y hy => ?_
  have hy' := (simulateQ_byteKeyImpl_linked aes Hid val hinj (f z.1) hreach z.2 h0.of_none y hy).1
  simp [hy'.good]

/-- The event of the result of a computation with no stream call has one probability in the byte
world and in the world of `law`. -/
theorem prEvent_byteKeyImpl_eq_law {α : Type} (oa : OracleComp (unifSpec + StreamWorld HashSpec C) α)
    (h : Reach NoStreamQuery (fun _ => True) oa) (s : KeyState C) (q : α → Prop) :
    Pr{let z ← (simulateQ (byteKeyImpl (C := C) aes) oa).run s}[q z.1] =
      Pr{let z ← law oa ((s.hash, ∅) : World HashSpec C)}[q z] := by
  have e := congrArg (fun m => Pr{let z ← m}[q z.1]) (simulateQ_byteKeyImpl_proj aes oa h s ∅)
  simp only [prEvent_map] at e
  rw [law, StateT.run'_eq, prEvent_map]
  exact e

end Flag

/-! ## The calls of the seed generation -/

section Seed

variable (aes : Aes)

/-- A lifted probabilistic computation respects any linked-key query restriction. -/
theorem reach_liftComp_keyQuery (Hid : KeyName C → Prop) (val : KeyName C → Seed) {β : Type}
    (x : ProbComp β) :
    Reach (KeyQuery Hid val) (fun _ => True) (liftComp x (unifSpec + StreamWorld HashSpec C)) := by
  induction x using OracleComp.inductionOn with
  | pure b =>
    rw [liftComp_pure]
    exact reach_pure trivial
  | query_bind t k ih =>
    rw [liftComp_bind, liftComp_query]
    have hq : ((OracleSpec.query t).cont <$> liftM (OracleSpec.query (OracleSpec.query t).input) :
        OracleComp (unifSpec + StreamWorld HashSpec C) _) =
        OracleComp.lift (OracleSpec.query (spec := unifSpec + StreamWorld HashSpec C) (Sum.inl t)) :=
      rfl
    rw [hq]
    exact ⟨trivial, fun u => ih u⟩

/-- A setup hash of another kind than a stream key has linked keys. -/
theorem reach_setupCall (Hid : KeyName C → Prop) (val : KeyName C → Seed) (q : SetupQuery C)
    (oa : OracleComp (unifSpec + HashSpec) Seed) (h : setupCall (romHash C aes) q = some oa) :
    Reach (KeyQuery Hid val) (fun _ => True) (Dkg.liftStreams (C := C) oa) :=
  reach_liftStreams_keyQuery Hid val oa (romHash_setup_offCells aes q oa h)

private theorem deriveKeys_reach (Hid : KeyName C → Prop) (val : KeyName C → Seed) (D : Coalition C)
    (phase : Phase) (i : C.Party) (view : C.Party → Parts C) :
    Reach (KeyQuery Hid val) (fun _ => True)
      (deriveKeys (hiddenHash (romHash C aes) D) phase i view) := by
  unfold deriveKeys
  dsimp only
  split_ifs <;>
  refine reach_bind (Q := fun _ => True) _ _ ?_ fun _ _ =>
    reach_bind (Q := fun _ => True) (Q' := fun _ => True) _ _ (reach_mapM _ (fun T => ?_) _)
      fun _ _ => reach_bind (Q := fun _ => True) (Q' := fun _ => True) _ _
        (reach_mapM _ (fun j => ?_) _) fun _ _ => reach_pure trivial
  all_goals first
    | exact reach_pure trivial
    | exact reach_setupCall aes Hid val (.derive _ _ _) _ rfl
    | (split_ifs <;> first
        | exact reach_pure trivial
        | exact reach_setupCall aes Hid val (.derive _ _ _) _ rfl)

private theorem commitRevealEcho_ok (Hid : KeyName C → Prop) (val : KeyName C → Seed) (D : Coalition C)
    (phase : Phase) (i : C.Party) (own : Parts C) :
    POk (E := E) (KeyQuery Hid val)
      (commitRevealEcho (hiddenHash (romHash C aes) D) phase i own :
        PartyM (StreamWorld HashSpec C) C E RealSpec _) := by
  unfold commitRevealEcho
  refine POk.bind (pOk_localStep (reach_mapM _ (fun j =>
    reach_setupCall aes Hid val (.commit _ _ _ _) _ rfl) _)) fun _ => ?_
  refine POk.bind (pOk_exchange _) fun _ => ?_
  refine POk.bind (pOk_exchange _) fun _ => ?_
  refine POk.bind (pOk_localStep (reach_mapM _ (fun j =>
    reach_setupCall aes Hid val (.commit _ _ _ _) _ rfl) _)) fun _ => ?_
  refine POk.bind (pOk_require _) fun _ => ?_
  refine POk.bind (pOk_localStep (deriveKeys_reach aes Hid val D _ i _)) fun _ => ?_
  refine POk.bind (pOk_localStep (reach_mapM _ (fun j =>
    reach_setupCall aes Hid val (.sharedKeys _ _) _ rfl) _)) fun _ => ?_
  refine POk.bind (pOk_exchange _) fun _ => ?_
  refine POk.bind (pOk_require _) fun _ => ?_
  exact pOk_pure _

/-- An honest operator's seed generation respects the linked-key query restriction. -/
theorem seedGen_ok (Hid : KeyName C → Prop) (val : KeyName C → Seed) (D : Coalition C)
    (i : C.Party) :
    POk (E := E) (KeyQuery Hid val)
      (seedGen (hiddenHash (romHash C aes) D) i : PartyM (StreamWorld HashSpec C) C E RealSpec _) := by
  unfold seedGen seedGenWith
  refine POk.bind (pOk_localStep (reach_liftComp_keyQuery Hid val _)) fun own => ?_
  refine POk.bind (commitRevealEcho_ok aes Hid val D _ i own) fun x => ?_
  rcases x with ⟨_, _, _⟩
  exact pOk_pure _

/-- Seed generation and its vote respect the linked-key query restriction if the network
adversary does. -/
theorem seedPhase_reach (Hid : KeyName C → Prop) (val : KeyName C → Seed) (D : Coalition C)
    (net : NetAdversary (StreamWorld HashSpec C) C E)
    (hstart : Reach (KeyQuery Hid val) (fun _ => True) net.start)
    (hnet : ∀ state sent, Reach (KeyQuery Hid val) (fun _ => True) (net.round state sent)) :
    Reach (KeyQuery Hid val) (fun _ => True) (seedPhase (hiddenHash (romHash C aes) D) D net) := by
  unfold seedPhase
  refine reach_bind _ _ hstart fun state _ => ?_
  refine reach_bind _ _ (executePhase_reach D net hnet _ _ _ fun i _ =>
    seedGen_ok aes Hid val D i) fun r _ => ?_
  rcases r with ⟨state', keys⟩
  refine reach_bind _ _ (voteRound_reach D net hnet _ _ fun j x hx => ?_) fun r' _ => ?_
  · obtain ⟨k, -, rfl⟩ := Option.map_eq_some_iff.1 hx
    exact reach_setupCall aes Hid val (.voteSeed _) _ rfl
  · rcases r' with ⟨_, _⟩
    exact reach_pure trivial

end Seed

/-! ## The calls of one ceremony request -/

/-- **The family calls no stream cell in the clear.** Its vote on the byte oracle and the public
steps of its programs call no cell of a stream key. A vote or a public step that calls the cell of
a stream key under a hidden name reads that key from the byte oracle, so the hop to the hidden
streams has no bound for it. The premise is in each claim of the family on the byte oracle. -/
structure MpcFamily.KeyCellsFree (F : MpcFamily C) : Prop where
  vote_offCells : ∀ (aes : Aes) (publicParam : PublicParam) (request : F.Request) (out : F.Out),
    AllQueriesSatisfy (F.runVote (romHash C aes) publicParam request out) (OffCells (C := C))
  program_lanesOff : ∀ (publicParam : PublicParam) (request : F.Request),
    ∀ i ∈ F.program publicParam request, i.Admissible (LanesOff (C := C))

/-- An operator that aborts immediately makes no disallowed local query. -/
theorem pOk_failure {Pl : (unifSpec + StreamWorld HashSpec C).Domain → Prop} {α : Type} :
    POk (E := E) Pl (failure : PartyM (StreamWorld HashSpec C) C E RealSpec α) :=
  reach_pure trivial

section Request

variable (aes : Aes) (D : Coalition C) (val : KeyName C → Seed) [Field E] [Algebra Bit E]
  (K : Constants C E)

private theorem party_linked {α : Type} (mode : ReshareMode) (em : Option (Emulation C)) (p : Program P)
    (hp : ∀ i ∈ p, i.Admissible (LanesOff (C := C))) (decode : P → Option α) (ctx : Context C)
    (hctx : CtxLinked D val ctx) (pub : P) (session : ℕ) :
    POk (KeyQuery (Hidden D) val)
      (Program.party (hiddenHash (romHash C aes) D) K mode em p decode ctx pub session) := by
  unfold Program.party
  refine POk.bind (exec_ok aes D _ _ (callsOk_keyQuery aes D val) K mode em p hp _ hctx) fun s => ?_
  split
  · exact pOk_pure _
  · exact pOk_failure

private theorem sessionParty_linked (F : MpcFamily C) (keyed : F.KeyCellsFree) (mode : ReshareMode)
    (session : ℕ) (i : C.Party) (keys : Option (Tsig.Keys C)) (tree : F.Request)
    (h : ∀ k, keys = some k → CtxLinked D val (contextOf i k)) :
    POk (KeyQuery (Hidden D) val)
      (sessionParty F (hiddenHash (romHash C aes) D) K mode session i keys tree) := by
  cases keys with
  | none => exact pOk_failure
  | some k =>
    unfold sessionParty
    exact party_linked aes D val K _ _ _ (keyed.program_lanesOff _ _) _ _ (h k rfl) _ _

/-- The keys of each honest operator are linked to `val`. -/
def KeysLinked (keys : C.Party → Option (Tsig.Keys C)) : Prop :=
  ∀ i k, i ∉ D.1 → keys i = some k → CtxLinked D val (contextOf i k)

/-- **The calls of one ceremony request** with the programs of the real ceremony, on linked keys,
with a network adversary with linked keys. -/
theorem sessionRequest_linked {α : Type} (F : MpcFamily C) (keyed : F.KeyCellsFree)
    (mode : ReshareMode)
    (sessions : ℕ) (net : NetAdversary (StreamWorld HashSpec C) C E)
    (hnet : ∀ state sent, Reach (KeyQuery (Hidden D) val) (fun _ => True) (net.round state sent))
    (keys : C.Party → Option (Tsig.Keys C)) (hkeys : KeysLinked D val keys) (tree : F.Request)
    (st : SessionState F net.State α) :
    Reach (KeyQuery (Hidden D) val) (fun _ => True)
      ((sessionRequest publicRoles (hiddenHash (romHash C aes) D) mode D sessions
        (localSessionParties fun session i =>
          sessionParty F (hiddenHash (romHash C aes) D) K mode session i (keys i))
        noMonitor net tree).run st) := by
  unfold sessionRequest
  simp only [StateT.run_bind, StateT.run_get, pure_bind, publicRoles]
  split_ifs
  · simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, localSessionParties]
    refine reach_bind _ _ (executePhase_reach D net hnet _ _ _ fun i hi =>
      sessionParty_linked aes D val K F keyed mode _ i (keys i) tree fun k hk =>
        hkeys i k hi hk) fun r _ => ?_
    rcases r with ⟨state, outputs⟩
    simp only [noMonitor, pure_bind]
    refine reach_bind _ _ (voteRound_reach D net hnet _ _ fun j x hx => ?_) fun r' _ => ?_
    · obtain ⟨t, -, hx⟩ := Option.bind_eq_some_iff.1 hx
      obtain ⟨k, -, rfl⟩ := Option.map_eq_some_iff.1 hx
      rw [F.runVote_hiddenHash]
      exact reach_liftStreams_keyQuery _ _ _ (keyed.vote_offCells aes _ _ _)
    · rcases r' with ⟨_, _⟩
      simp only [StateT.run_set, StateT.run_pure, pure_bind]
      exact reach_pure trivial
  · simp only [StateT.run_pure]
    exact reach_pure trivial

end Request

end ThresholdLeanXmss.Mpc
