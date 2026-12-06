module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.TableEncode

/-!
# The setup prefix as a hidden-seed program

`EncRel` relates a computation of the hidden-seed program to a computation of the forger, with the
two tables in exchanged places.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS sampleSeeds samplePairKeys

variable {C : Committee} {E : Type}

/-- A seed generation step whose output is the operator's keys. -/
abbrev LocalStep (C : Committee) (E : Type) :=
  Step (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C)

section Rel

variable (D : Coalition C) (hn : C.n ≤ 256) (own : C.Party → Parts C)

/-- **The exchange relation**. Under the real game of `commitEncoding`, the hidden-seed
computation runs as the computation of the forger in the random oracle, with the setup
table and the outer cache in exchanged places. -/
def EncRel {β : Type} (x : StateT (TableState C) (OracleComp (EncSpec D)) β) (y : SetupM C β) :
    Prop :=
  ∀ s c, (simulateQ ((commitEncoding hn D).realImpl own) (x.run { s with table := c })).run s.table =
    (fun z => ((z.1.1, { z.1.2 with table := z.2 }), z.1.2.table)) <$>
      (simulateQ HashSpec.romImpl (y.run s)).run c

variable {D hn own}

private theorem EncRel.pure {β : Type} (b : β) : EncRel D hn own (pure b) (pure b) := fun s c => by simp

private theorem EncRel.bind {β γ : Type} {x : StateT (TableState C) (OracleComp (EncSpec D)) β}
    {y : SetupM C β} {f : β → StateT (TableState C) (OracleComp (EncSpec D)) γ}
    {g : β → SetupM C γ} (h : EncRel D hn own x y) (hf : ∀ b, EncRel D hn own (f b) (g b)) :
    EncRel D hn own (x >>= f) (y >>= g) := fun s c => by
  simp only [StateT.run_bind, simulateQ_bind, map_bind]
  rw [h s c, bind_map_left]
  exact bind_congr fun z => hf z.1.1 z.1.2 z.2

private theorem EncRel.sequenceFin {β : Type} :
    ∀ {n : ℕ} {xs : Fin n → StateT (TableState C) (OracleComp (EncSpec D)) β}
      {ys : Fin n → SetupM C β}, (∀ i, EncRel D hn own (xs i) (ys i)) →
        EncRel D hn own (OverPermutation.sequenceFin xs) (OverPermutation.sequenceFin ys)
  | 0, _, _, _ => EncRel.pure _
  | _ + 1, _, _, h => (h 0).bind fun _ => (EncRel.sequenceFin fun i => h i.succ).bind fun _ =>
      EncRel.pure _

private theorem EncRel.mapM {α β : Type} {f : α → StateT (TableState C) (OracleComp (EncSpec D)) β}
    {g : α → SetupM C β} (h : ∀ a, EncRel D hn own (f a) (g a)) :
    ∀ l : List α, EncRel D hn own (l.mapM f) (l.mapM g)
  | [] => by simpa using EncRel.pure []
  | a :: l => by
    simp only [List.mapM_cons]
    exact (h a).bind fun _ => (EncRel.mapM h l).bind fun _ => EncRel.pure _

private theorem EncRel.log : EncRel D hn own ((fun s => s.log) <$> get) ((fun s => s.log) <$> get) :=
  fun s c => by simp

variable (D hn own)

private theorem encRel_stream (aes : Aes) (logged : Bool) {α : Type}
    (oa : OracleComp (unifSpec + StreamWorld HashSpec C) α) :
    EncRel D hn own (simulateQ (encStream D logged) oa)
      (simulateQ ((byteWorld (C := C) aes).streamCall logged) oa) :=
  fun s c => run_simulateQ_encStream D hn aes own logged oa s c

private theorem liftStreams_query (x : HashInput) :
    liftStreams (C := C) (liftM (OracleSpec.query (spec := unifSpec + HashSpec) (.inr x)) :
        OracleComp (unifSpec + HashSpec) (BitVec 256)) =
      (liftM (OracleSpec.query (spec := unifSpec + StreamWorld HashSpec C) (.inr (.inl x))) :
        OracleComp _ (BitVec 256)) :=
  rfl

/-- An honest commit call reads the setup table at the commit input, with no log. -/
theorem honest_commit_eq (aes : Aes) (i j : C.Party) (r : List Seed) :
    (byteWorld (C := C) aes).roles.honest
        (((byteWorld (C := C) aes).emulatedHash D).commit .seedGen i j r) =
      seedOfOutput <$> (tableCall (commitBytes .seedGen i j r) : SetupM C HashOutput) := by
  have hset : ∃ q : SetupQuery C, setupBytes q = commitBytes .seedGen i j r :=
    ⟨.commit .seedGen i j r, rfl⟩
  change simulateQ ((byteWorld (C := C) aes).streamCall false) (liftStreams (C := C)
    ((fun v => Hash.Keccak.Lanes4.read { data := v.toArray } 0) <$> (Hash.Keccak.digestEquiv <$>
      (liftM (OracleSpec.query (spec := unifSpec + HashSpec) (.inr (EthLib.Base.listEquivByteArray.symm
        { data := (commitBytes Phase.seedGen i j r).toArray }))) :
          OracleComp (unifSpec + HashSpec) (BitVec 256))))) = _
  simp only [EthLib.Base.listEquivByteArray, Equiv.coe_fn_symm_mk]
  rw [liftStreams_map, liftStreams_map, liftStreams_query, Functor.map_map, simulateQ_map]
  change seedOfOutput <$> simulateQ ((byteWorld (C := C) aes).streamCall false)
    (liftM (OracleSpec.query (spec := unifSpec + StreamWorld HashSpec C)
      (.inr (.inl (commitBytes Phase.seedGen i j r)))) : OracleComp _ HashOutput) = _
  rw [simulateQ_spec_query]
  simp [ForgerWorld.streamCall, byteWorld, byteCall, hset]

/-- A derivation of an honest pair is the commit call of its sender to its receiver. -/
private theorem encRel_derive (aes : Aes) (i j : C.Party) (hi : i ∉ D.1) :
    EncRel D hn own
      (StateT.lift (seedOfOutput <$> query (spec := EncSpec D) (.inr ⟨(i, j), hi⟩)))
      ((byteWorld (C := C) aes).roles.honest (((byteWorld (C := C) aes).emulatedHash D).commit
        .seedGen i j (revealTo .seedGen (own i) i j))) := fun s c => by
  rw [honest_commit_eq D aes]
  simp [tableCall, simulateQ_romImpl_liftM_run]
  rw [SecretEncoding.realImpl_run_derive]
  simp only [Functor.map_map]
  rfl

end Rel

section Program

variable (aes : Aes) (D : Coalition C)

/-- **The setup prefix as a hidden-seed program**. The start of the adversary, a derivation for
each honest pair in the place of the commit calls, the round of the adversary on the commit
messages to the coalition, and the log. -/
def setupEnc (A : NetAdversary (StreamWorld HashSpec C) C E) :
    StateT (TableState C) (OracleComp (EncSpec D))
      (List (HashInput × HashOutput) × (C.Party → C.Party → Option (Msg E))) := do
  let state ← simulateQ (encStream D true) A.start
  let commitments ← OverPermutation.sequenceFin fun i => if hi : i ∈ D.1 then pure [] else
    C.parties.mapM fun j => StateT.lift (seedOfOutput <$> query (spec := EncSpec D) (.inr ⟨(i, j), hi⟩))
  let r ← simulateQ (encStream D true) (A.round state fun c i =>
    if c ∈ D.1 ∧ i ∉ D.1 then commitOutbox i (commitments i) c else none)
  let log ← (fun s => s.log) <$> get
  pure (log, r.2)

/-- `setupPrefixNormal` with fixed parts. -/
def setupNormalWith (A : NetAdversary (StreamWorld HashSpec C) C E) (parts : C.Party → Parts C) :
    SetupM C (List (HashInput × HashOutput) × (C.Party → C.Party → Option (Msg E))) := do
  let state ← (byteWorld (C := C) aes).roles.adversary A.start
  let commitments ← OverPermutation.sequenceFin fun i => if i ∈ D.1 then pure [] else
    (byteWorld (C := C) aes).roles.honest
      (commitQueries ((byteWorld (C := C) aes).emulatedHash D) .seedGen i (parts i))
  let r ← (byteWorld (C := C) aes).roles.adversary (A.round state fun c i =>
    if c ∈ D.1 ∧ i ∉ D.1 then commitOutbox i (commitments i) c else none)
  let log ← (fun s => s.log) <$> get
  pure (log, r.2)

/-- Under the real game of `commitEncoding` for the parts `own`, `setupEnc` runs as
`setupPrefixNormal` with the parts `own`. -/
theorem encRel_setupEnc (hn : C.n ≤ 256) (A : NetAdversary (StreamWorld HashSpec C) C E)
    (own : C.Party → Parts C) : EncRel D hn own (setupEnc D A) (setupNormalWith aes D A own) := by
  refine (encRel_stream D hn own aes true _).bind fun state => ?_
  refine (EncRel.sequenceFin fun i => ?_).bind fun commitments =>
    (encRel_stream D hn own aes true _).bind fun r => EncRel.log.bind fun log => EncRel.pure _
  by_cases hi : i ∈ D.1
  · simp only [hi, ↓reduceDIte, ↓reduceIte]
    exact EncRel.pure _
  · simp only [hi, ↓reduceDIte, ↓reduceIte, commitQueries, ForgerWorld.roles, simulateQ_list_mapM]
    exact EncRel.mapM (fun j => encRel_derive D hn own aes i j hi) C.parties

end Program

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing
