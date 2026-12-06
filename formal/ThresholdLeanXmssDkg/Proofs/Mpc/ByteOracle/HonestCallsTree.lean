module

public import ThresholdLeanXmssDkg.Proofs.Mpc.ByteOracle.HonestCallsReal

/-!
# The tree of the dealer by name makes no keyed byte call outside the held keys

The clear evaluation calls the lanes only at the inputs of its public steps
(`clearFrom_allQueries_of`), and a family with `KeyedCellsFree` calls no keyed cell there.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.Hash.Keccak (lanesBytes)
open EthLib.Base (listEquivByteArray)
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS
attribute [local instance] Classical.propDecidable

variable {C : Committee}

/-! ## The clear evaluation -/

section Clear

variable {ι P : Type} {hs : OracleSpec ι} {Q : (unifSpec + hs).Domain → Prop}
  (hash : Tsig.Hash C (OracleComp (unifSpec + hs))) (G : Array UInt64 → Prop)
  (hl : ∀ x, G x → AllQueriesSatisfy (hash.lanes x) Q)
include hl

/-- The clear evaluation calls the lanes only at the inputs of its public steps and the PRF only
under its seeds. -/
theorem clearFrom_allQueries_of (seeds : C.Term → Seed)
    (hp : ∀ T x, AllQueriesSatisfy (hash.prf (seeds T) x) Q) :
    ∀ prog : Program P, (∀ i ∈ prog, i.Admissible G) →
      ∀ cs : ClearState P, AllQueriesSatisfy (prog.clearFrom hash seeds none cs) Q := by
  have hF : ∀ x, AllQueriesSatisfy (Tsig.F hash seeds x) Q := fun x =>
    allQueriesSatisfy_bind (allQueries_mapM _ (fun T => hp T x) _) fun _ => allQueriesSatisfy_pure _ _
  have hclear : ∀ (cs : ClearState P) (i : Instr P), i.Admissible G →
      AllQueriesSatisfy (i.clear hash seeds none cs) Q := by
    intro cs i hi
    cases i with
    | input block select =>
      simp only [Instr.clear, pure_bind]
      exact allQueriesSatisfy_bind (allQueries_mapM _ hF _) fun _ => allQueriesSatisfy_pure _ _
    | «public» step =>
      exact allQueriesSatisfy_bind ((hi.publicQueries cs.pub).simulateQ (impl := publicImpl hash) hl)
        fun _ => allQueriesSatisfy_pure _ _
    | _ => exact allQueriesSatisfy_pure _ _
  intro prog
  induction prog with
  | nil => intro _ cs; exact allQueriesSatisfy_pure _ _
  | cons i prog ih =>
    intro hprog cs
    simp only [Program.clearFrom, List.foldlM_cons]
    refine allQueriesSatisfy_bind ?_ fun cs' => ih (fun j hj => hprog j (List.mem_cons_of_mem _ hj)) cs'
    unfold Instr.clearStep
    split_ifs
    · exact allQueriesSatisfy_pure _ _
    · refine allQueriesSatisfy_bind (hclear cs i (hprog i List.mem_cons_self)) fun r => ?_
      cases r <;> exact allQueriesSatisfy_pure _ _

end Clear

/-! ## By name -/

/-- `isQueryBoundP_liftNamed` for the byte calls at keyed cells outside `Fs`. -/
private theorem isQueryBoundP_liftNamed_outside (Fs : Finset Seed) {α : Type}
    (oa : OracleComp (unifSpec + StreamWorld HashSpec C) α) (n : ℕ)
    (h : IsQueryBoundP oa (WorldCounted (hs := HashSpec) (C := C)
      fun x => ∃ k o, x = cellOf (C := C) (keyCell (C := C)) k o ∧ k ∉ Fs) n) :
    IsQueryBoundP (simulateQ (liftNamed (C := C) (Q := KeyCell C)) oa)
      (KeyedByte (C := C) (keyCell (C := C)) Fs) n := by
  refine isQueryBoundP_simulateQ_of_step _ _ _ (fun t => ?_) oa n h
  rcases t with m | x | s
  · exact (isQueryBoundP_query_iff _ _ _).2 fun h => (h : False).elim
  · refine (isQueryBoundP_query_iff _ _ _).2 fun hx => ?_
    have : WorldCounted (hs := HashSpec) (C := C)
        (fun x => ∃ k o, x = cellOf (C := C) (keyCell (C := C)) k o ∧ k ∉ Fs) (.inr (.inl x)) := hx
    simp only [this, ite_true]
    exact Nat.one_pos
  · exact (isQueryBoundP_query_iff _ _ _).2 fun h => (h : False).elim

variable (aes : Aes) (D : Coalition C) (p : KeyName C → Seed) (Fs : Finset Seed)

/-- A lane call at an unkeyed input spends no keyed byte query. -/
theorem namedHash_lanes_keyedFree (x : Array UInt64)
    (hx : ¬ KeyedCellInput (C := C) (keyCell (C := C)) (lanesBytes x)) :
    IsQueryBoundP ((namedHash aes D p Finset.univ).lanes x) (KeyedByte (C := C) (keyCell (C := C)) Fs)
      0 := by
  change IsQueryBoundP (simulateQ (liftNamed (C := C) (Q := KeyCell C))
    (Dkg.liftStreams (C := C) ((romHash C aes).lanes x))) _ 0
  refine isQueryBoundP_liftNamed Fs _ 0 ?_
  rw [liftStreams_lanes, isQueryBoundP_query_bind_iff]
  exact ⟨Or.inl hx, fun _ => isQueryBoundP_pure _ _ _⟩

/-- A PRF call under a held key or a placeholder spends no keyed byte query outside the held
set. -/
theorem namedHash_prf_keyedFree (seed : Seed) (hseed : seed ∈ Fs ∨ ∃ n, p n = seed) (x : Tsig.Point) :
    IsQueryBoundP ((namedHash aes D p Finset.univ).prf seed x)
      (KeyedByte (C := C) (keyCell (C := C)) Fs) 0 := by
  show IsQueryBoundP (match placeName p Finset.univ seed with
    | some n => _
    | none => _) _ 0
  cases hn : placeName p Finset.univ seed with
  | some n =>
    exact isQueryBoundP_map_of _ (isQueryBoundP_map_of _
      ((isQueryBoundP_query_iff _ _ 0).2 fun h => (h : False).elim))
  | none =>
    have hin : seed ∈ Fs := hseed.resolve_right fun ⟨n, e⟩ => by
      have h' : ∃ n ∈ (Finset.univ : Finset (KeyName C)), p n = seed := ⟨n, Finset.mem_univ _, e⟩
      unfold placeName at hn
      split_ifs at hn
    change IsQueryBoundP (simulateQ (liftNamed (C := C) (Q := KeyCell C))
      (Dkg.liftStreams (C := C) ((romHash C aes).prf seed x))) _ 0
    refine isQueryBoundP_liftNamed_outside Fs _ 0 (liftStreams_bound ?_)
    rw [romHash_prf_eq]
    exact isQueryBoundP_map_of _ ((isQueryBoundP_query_iff _ _ 0).2
      fun ⟨k, o, e, hk⟩ => (hk ((prfInput_eq_cellOf e) ▸ hin)).elim)

variable {F : MpcFamily C} in
/-- **The clear evaluation by name** on seeds of `Fs` or placeholders makes no byte call at a keyed
cell outside `Fs`. -/
theorem evaluate_namedHash_keyedFree (unkeyed : F.KeyedCellsFree) (seeds : C.Term → Seed)
    (hseeds : ∀ T, seeds T ∈ Fs ∨ ∃ n, p n = seeds T) (publicParam : PublicParam) (tree : F.Request) :
    IsQueryBoundP (F.evaluate (namedHash aes D p Finset.univ).toHash publicParam seeds tree)
      (KeyedByte (C := C) (keyCell (C := C)) Fs) 0 := by
  have hl : ∀ x, ¬ KeyedCellInput (C := C) (keyCell (C := C)) (lanesBytes x) →
      AllQueriesSatisfy ((namedHash aes D p Finset.univ).toHash.lanes x)
        fun t => ¬ KeyedByte (C := C) (keyCell (C := C)) Fs t := fun x hx =>
    (isQueryBoundP_zero_iff _ _).1 ((namedHash_lanes_keyedFree aes D p Fs x hx).of_imp
      fun _ ht => not_not.mp ht)
  have hp : ∀ T x, AllQueriesSatisfy ((namedHash aes D p Finset.univ).toHash.prf (seeds T) x)
      fun t => ¬ KeyedByte (C := C) (keyCell (C := C)) Fs t := fun T x =>
    (isQueryBoundP_zero_iff _ _).1 ((namedHash_prf_keyedFree aes D p Fs _ (hseeds T) x).of_imp
      fun _ ht => not_not.mp ht)
  exact ((isQueryBoundP_zero_iff _ _).2 (allQueriesSatisfy_map' _
    (clearFrom_allQueries_of (namedHash aes D p Finset.univ).toHash _ hl seeds hp _
      (unkeyed.program_unkeyed publicParam tree) _))).of_imp fun _ ht => not_not.mpr ht

/-- The seeds of the game are keys of an operator or `zeroSeed`. -/
theorem gameSeeds_mem (keys : C.Party → Option (Tsig.Keys C)) (hzero : zeroSeed ∈ Fs)
    (hkeys : ∀ i k, keys i = some k → ∀ T, k.seed T ∈ Fs ∨ ∃ n, p n = k.seed T) (T : C.Term) :
    gameSeeds D keys T ∈ Fs ∨ ∃ n, p n = gameSeeds D keys T := by
  unfold gameSeeds
  split
  · rename_i i _
    cases hk : keys i with
    | none => exact Or.inl hzero
    | some k => exact hkeys i k hk T
  · exact Or.inl hzero

variable (F : MpcFamily C) in
/-- **The monitor of wrong trees by name** on the keys `keys` makes no byte call at a keyed cell
outside `Fs`. -/
def WrongOutputHonestCalls (keys : C.Party → Option (Tsig.Keys C)) : Prop :=
  ∀ tree outputs, IsQueryBoundP ((wrongOutput (F := F) (namedHash aes D p Finset.univ).toHash D) keys tree
    outputs) (KeyedByte (C := C) (keyCell (C := C)) Fs) 0

/-- The monitor of wrong trees by name makes no keyed byte call outside `Fs`, when `zeroSeed ∈ Fs` and
each seed of the keys is a key of `Fs` or a placeholder. -/
private theorem wrongOutputHonestCalls_of_mem {F : MpcFamily C} (unkeyed : F.KeyedCellsFree)
    (keys : C.Party → Option (Tsig.Keys C)) (hzero : zeroSeed ∈ Fs)
    (hkeys : ∀ i k, keys i = some k → ∀ T, k.seed T ∈ Fs ∨ ∃ n, p n = k.seed T) :
    WrongOutputHonestCalls aes D p Fs F keys := fun tree _ =>
  isQueryBoundP_bind_zero _ _ (evaluate_namedHash_keyedFree aes D p Fs unkeyed _
    (gameSeeds_mem D p Fs keys hzero hkeys) _ tree) fun _ => isQueryBoundP_pure _ _ _

/-- **The monitor of wrong trees of the real game by name** on the dealt keys of placeholders makes
no keyed byte call outside `heldKeySet` of the seed generation. -/
theorem wrongOutputHonestCalls {F : MpcFamily C} (unkeyed : F.KeyedCellsFree) {S : Type}
    (x : S × (C.Party → Option (Tsig.Keys C)) × Bool) :
    WrongOutputHonestCalls aes D p (heldKeySet x.2.1) F
      (committed x.2.2 (dealtOf D (x, fun T => p (.term T), fun q => p (.pair q)))) :=
  wrongOutputHonestCalls_of_mem aes D p _ unkeyed _ (Finset.mem_insert_self _ _) fun i k hk =>
    (dealtOf_placeholder_keys_mem D x p x.2.2 i k hk).1

end ThresholdLeanXmss.Mpc
