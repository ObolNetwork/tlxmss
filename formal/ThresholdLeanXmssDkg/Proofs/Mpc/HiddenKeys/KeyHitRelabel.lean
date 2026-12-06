module

public import ThresholdLeanXmssDkg.Proofs.Mpc.ByteOracle.NaturalExec

/-!
# Relabeling operator keys

Relabeling keys in real or emulated ceremony programs gives the same computation as relabeling
the keys used by the hash.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} {P : Type}

/-- The keys after the map `σ` of each seed and each pair key. -/
def relabelKeys (σ : Seed → Seed) (keys : Tsig.Keys C) : Tsig.Keys C :=
  { keys with seed := fun T => σ (keys.seed T), pairKey := fun j => σ (keys.pairKey j) }

/-- The context after the map `σ` of each key. -/
private def relabelCtx (σ : Seed → Seed) (ctx : Context C) : Context C :=
  ⟨ctx.self, relabelKeys σ ctx.keys, ⟨fun T => σ (ctx.prss.term T), fun j => σ (ctx.prss.pair j)⟩⟩

/-- The hash calls that apply `σ` to the key of each stream, PRF and mask call. -/
def relabelHash {m : Type → Type} (σ : Seed → Seed) (hash : Hash C m) : Hash C m :=
  { hash with
    prf := fun seed x => hash.prf (σ seed) x
    mask := fun key x message J => hash.mask (σ key) x message J
    stream := fun name key ρ idx position => hash.stream name (σ key) ρ idx position }

/-- The hash calls of the signing scheme that apply `σ` to the key of each PRF and mask call. -/
def relabelTsig {m : Type → Type} (σ : Seed → Seed) (hash : Tsig.Hash C m) : Tsig.Hash C m :=
  { hash with
    prf := fun seed x => hash.prf (σ seed) x
    mask := fun key x message J => hash.mask (σ key) x message J }

/-- Projection to the signing hash commutes with relabeling keys. -/
theorem toHash_relabelHash {m : Type → Type} (σ : Seed → Seed) (hash : Hash C m) :
    (relabelHash σ hash).toHash = relabelTsig σ hash.toHash := rfl

/-- The context of an operator after the map of its keys. -/
private theorem contextOf_relabelKeys (σ : Seed → Seed) (i : C.Party) (keys : Tsig.Keys C) :
    contextOf i (relabelKeys σ keys) = relabelCtx σ (contextOf i keys) := rfl

/-- The state of an operator after the map of its keys. -/
private def relabelState (σ : Seed → Seed) (s : ExecState C P) : ExecState C P :=
  { s with ctx := relabelCtx σ s.ctx }

section Exec

variable (hash : Hash C (OracleComp (unifSpec + hs))) (σ : Seed → Seed) [Field E] [Algebra Bit E]
  (K : Constants C E) (mode : ReshareMode)

private theorem instrExec_relabel (em : Option (Emulation C)) (instr : Instr P) (s : ExecState C P) :
    (instr.exec hash K mode em).run (relabelState σ s) =
      (fun p => (p.1, relabelState σ p.2)) <$> (instr.exec (relabelHash σ hash) K mode em).run s := by
  cases instr with
  | input block select =>
    simp only [Instr.exec, StateT.run_bind, StateT.run_get, pure_bind, party, StateT.run_lift,
      bind_assoc, StateT.run_set, map_bind, map_pure]
    rfl
  | and =>
    have hl : (relabelState σ s).layer = s.layer := rfl
    have hc : (relabelState σ s).circuits = s.circuits := rfl
    simp only [Instr.exec, StateT.run_bind, StateT.run_get, pure_bind, hl, hc]
    split_ifs with h
    · simp only [party, StateT.run_lift, bind_assoc, pure_bind, StateT.run_bind, StateT.run_set,
        map_bind, map_pure]
      rfl
    · rfl
  | out =>
    simp only [Instr.exec, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_set, map_pure]
    rfl
  | rerand =>
    simp only [Instr.exec, StateT.run_bind, StateT.run_get, pure_bind, party, StateT.run_lift,
      bind_assoc, StateT.run_set, map_bind, map_pure]
    rfl
  | check =>
    simp only [Instr.exec, StateT.run_bind, StateT.run_get, pure_bind, party, StateT.run_lift,
      bind_assoc, StateT.run_set, map_bind, map_pure]
    rfl
  | «open» store =>
    simp only [Instr.exec, StateT.run_bind, StateT.run_get, pure_bind, party, StateT.run_lift,
      bind_assoc, StateT.run_set, map_bind, map_pure]
    rfl
  | «public» step =>
    simp only [Instr.exec, StateT.run_bind, StateT.run_get, pure_bind, party, StateT.run_lift,
      bind_assoc, map_bind]
    refine bind_congr fun pub => ?_
    cases pub with
    | none => simp only [StateT.run_failure, OptionT.map_failure]
    | some pub => rfl

private theorem programExec_relabel (em : Option (Emulation C)) :
    ∀ (p : Program P) (s : ExecState C P), (p.exec hash K mode em).run (relabelState σ s) =
      (fun q => (q.1, relabelState σ q.2)) <$> (p.exec (relabelHash σ hash) K mode em).run s
  | [], s => by simp only [Program.exec, StateT.run_pure, map_pure]
  | instr :: p, s => by
    simp only [Program.exec, StateT.run_bind, instrExec_relabel, map_bind, bind_map_left,
      programExec_relabel em p]

/-- The program of an operator on the keys after the map `σ` is the program on the keys before
the map, with the hash calls that apply `σ` to each key. -/
private theorem programParty_relabel {α : Type} (em : Option (Emulation C)) (p : Program P)
    (decode : P → Option α) (ctx : Context C) (pub : P) (session : ℕ) :
    Program.party hash K mode em p decode (relabelCtx σ ctx) pub session =
      Program.party (relabelHash σ hash) K mode em p decode ctx pub session := by
  have hstart : ExecState.start (relabelCtx σ ctx) pub session =
      relabelState σ (ExecState.start ctx pub session) := rfl
  simp only [Program.party, ExecM.runFrom, hstart, programExec_relabel, Functor.map_map,
    bind_map_left]
  rfl

end Exec

section Clear

variable (hash : Tsig.Hash C (OracleComp (unifSpec + hs))) (σ : Seed → Seed)

private theorem instrClear_relabel (seeds : C.Term → Seed) (second : Option (C.Term → Seed))
    (s : ClearState P) (instr : Instr P) :
    Instr.clear hash (fun T => σ (seeds T)) (second.map fun seeds' T => σ (seeds' T)) s instr =
      Instr.clear (relabelTsig σ hash) seeds second s instr := by
  cases instr <;> cases second <;> rfl

private theorem clearFrom_relabel (seeds : C.Term → Seed) (second : Option (C.Term → Seed))
    (p : Program P) (s : ClearState P) :
    p.clearFrom hash (fun T => σ (seeds T)) (second.map fun seeds' T => σ (seeds' T)) s =
      p.clearFrom (relabelTsig σ hash) seeds second s := by
  have hstep : Instr.clearStep (P := P) hash (fun T => σ (seeds T))
      (second.map fun seeds' T => σ (seeds' T)) =
        Instr.clearStep (relabelTsig σ hash) seeds second := by
    funext s instr
    simp only [Instr.clearStep, instrClear_relabel]
  simp only [Program.clearFrom, hstep]

/-- Relabeling the term seeds in clear evaluation is equivalent to relabeling its signing hash.
-/
theorem clear_relabel (seeds : C.Term → Seed) (p : Program P) (pub : P) :
    p.clear hash (fun T => σ (seeds T)) pub = p.clear (relabelTsig σ hash) seeds pub :=
  clearFrom_relabel hash σ seeds none p (ClearState.start pub)

end Clear

/-- Relabeling seeds preserves the public parameter selected for the game. -/
theorem gameParam_relabel (σ : Seed → Seed) (D : Coalition C)
    (keys : C.Party → Option (Tsig.Keys C)) :
    gameParam D (fun i => (keys i).map (relabelKeys σ)) = gameParam D keys := by
  unfold gameParam
  simp only [Option.isSome_map, Option.map_map]
  rfl

section Party

variable (hash : Hash C (OracleComp (unifSpec + hs))) (σ : Seed → Seed) [Field E] [Algebra Bit E]
  (K : Constants C E) (F : MpcFamily C) (mode : ReshareMode)

/-- A real ceremony operator on relabeled keys runs the original program with a relabeled hash.
-/
theorem sessionParty_relabel (session : ℕ) (i : C.Party) (keys : Option (Tsig.Keys C))
    (tree : F.Request) :
    sessionParty F hash K mode session i (keys.map (relabelKeys σ)) tree =
      sessionParty F (relabelHash σ hash) K mode session i keys tree := by
  cases keys with
  | none => rfl
  | some keys =>
    simp only [Option.map_some, sessionParty, contextOf_relabelKeys, programParty_relabel]
    rfl

/-- An emulated operator on relabeled keys runs with the same shifts under the relabeled hash.
-/
theorem emulatedSessionParty_relabel (D : Coalition C) (shifts : List (List Bit)) (session : ℕ)
    (i : C.Party) (keys : Option (Tsig.Keys C)) (tree : F.Request) :
    emulatedSessionParty F hash K mode D shifts session i (keys.map (relabelKeys σ))
        tree =
      emulatedSessionParty F (relabelHash σ hash) K mode D shifts session i keys
        tree := by
  cases keys with
  | none => rfl
  | some keys =>
    simp only [Option.map_some, emulatedSessionParty, contextOf_relabelKeys, programParty_relabel]
    rfl

end Party

/-- The vote reads no key, so the map `σ` of the keys does not change it. -/
theorem MpcFamily.runVote_relabel (F : MpcFamily C) (hash : Hash C (OracleComp (unifSpec + hs)))
    (σ : Seed → Seed) (publicParam : PublicParam) (request : F.Request) (out : F.Out) :
    F.runVote (relabelHash σ hash) publicParam request out = F.runVote hash publicParam request out := by
  unfold MpcFamily.runVote
  congr 1

/-- The oracles of `main` read no key through the hash of the ceremony requests. -/
theorem mpcImpl_relabel {m : Type → Type} [Monad m] (Ro : Roles hs m)
    (hash : Hash C (OracleComp (unifSpec + hs))) (σ : Seed → Seed) (F : MpcFamily C)
    (mode : ReshareMode) (D : Coalition C) (sessions : ℕ)
    (program : ℕ → F.Request → OracleComp (unifSpec + hs) (C.Party → PartyM hs C E RealSpec F.Out))
    (monitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
      OracleComp (unifSpec + hs) Bool) {X : MpcAux hs F} (A : MpcAdversary hs F E X) :
    mpcImpl Ro (relabelHash σ hash) mode D sessions program monitor A =
      mpcImpl Ro hash mode D sessions program monitor A := by
  funext t
  rcases t with t | (tree | x) | (_ | state)
  · rfl
  · simp only [mpcImpl, sessionRequest, MpcFamily.runVote_relabel]
  · rfl
  · rfl
  · rfl

/-- Relabeling operator keys commutes with replacing the hidden term seeds and pair keys. -/
theorem relabelKeys_hiddenKeys (σ : Seed → Seed) (D : Coalition C) (fresh : C.Term → Seed)
    (pairs : C.Pair → Seed) (i : C.Party) (keys : Tsig.Keys C) :
    relabelKeys σ (hiddenKeys D fresh pairs i keys) =
      hiddenKeys D (fun T => σ (fresh T)) (fun q => σ (pairs q)) i (relabelKeys σ keys) := by
  simp only [relabelKeys, hiddenKeys, dealtKeys, Tsig.Keys.mk.injEq, true_and]
  constructor
  · funext T
    split_ifs <;> rfl
  · funext j
    split_ifs <;> rfl

/-- A map that fixes each key of `keys` fixes `keys`. -/
theorem relabelKeys_of_fix (σ : Seed → Seed) (keys : Tsig.Keys C)
    (hseed : ∀ T, σ (keys.seed T) = keys.seed T) (hpair : ∀ j, σ (keys.pairKey j) = keys.pairKey j) :
    relabelKeys σ keys = keys := by
  simp only [relabelKeys, hseed, hpair]

/-- Mapping each operator's output commutes with retaining the committed outputs. -/
theorem committed_map {α β : Type} (f : α → β) (ok : Bool) (outputs : C.Party → Option α)
    (i : C.Party) : committed ok (fun i => (outputs i).map f) i = (committed ok outputs i).map f := by
  unfold committed
  split_ifs <;> rfl

/-- The seeds of the game after the map `σ` of the keys, for a map that fixes `zeroSeed`. -/
theorem gameSeeds_relabel (σ : Seed → Seed) (hzero : σ zeroSeed = zeroSeed) (D : Coalition C)
    (keys : C.Party → Option (Tsig.Keys C)) (T : C.Term) :
    gameSeeds D (fun i => (keys i).map (relabelKeys σ)) T = σ (gameSeeds D keys T) := by
  unfold gameSeeds
  simp only [Option.isSome_map]
  split
  · next i _ =>
    cases keys i with
    | none => exact hzero.symm
    | some k => rfl
  · exact hzero.symm

end ThresholdLeanXmss.Mpc
