module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.EchoProgram

/-!
# The shared-key cells compared by honest operators

The extracted views determine the term inputs.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing.Echo

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable Set.monad
attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS sampleSeeds samplePairKeys

variable {C : Committee}

/-- The derivation input for a term in one operator's view. -/
def termInput (view : C.Party → C.Party → Parts C) (i : C.Party) (T : C.Term) : HashInput :=
  deriveBytes .seedGen .term ((C.parties.filter (· ∈ C.holders T)).map fun j => (view i j).term T)

/-- The seed read from the term cell for one operator's view. -/
def termSeed (table : HashSpec.QueryCache) (view : C.Party → C.Party → Parts C)
    (i : C.Party) (T : C.Term) : Seed :=
  ((table (termInput view i T)).map seedOfOutput).getD zeroSeed

/-- The shared-key hash input for a sender and receiver under the given table and views. -/
def input (table : HashSpec.QueryCache) (view : C.Party → C.Party → Parts C)
    (i j : C.Party) : HashInput :=
  sharedKeysBytes .seedGen ((sharedTerms i j).map (termSeed table view i))

/-- **Echo comparison hit**. Both lists use filled term cells and hash to the same digest at
distinct shared-key inputs. -/
def PairHit (view : C.Party → C.Party → Parts C) (i j : C.Party) (table : HashSpec.QueryCache) : Prop :=
  input table view i j ≠ input table view j i ∧
    (∃ y, table (input table view i j) = some y ∧ table (input table view j i) = some y) ∧
    ∀ T ∈ sharedTerms i j, (table (termInput view i T)).isSome ∧ (table (termInput view j T)).isSome

/-- **Honest echo collision**. Distinct shared-term lists of honest operators give the same
digest in the echo check. -/
def Hit (D : Coalition C) (view : C.Party → C.Party → Parts C) (table : HashSpec.QueryCache) : Prop :=
  ∃ i, i ∉ D.1 ∧ ∃ j, j ∉ D.1 ∧ PairHit view i j table

/-- If every operator has the same view, no honest echo collision occurs. -/
theorem noHit_common (D : Coalition C) (view : C.Party → Parts C) (table : HashSpec.QueryCache) :
    ¬ Hit D (fun _ => view) table := by
  rintro ⟨i, -, j, -, hne, -⟩
  apply hne
  unfold input
  rw [sharedTerms_comm i j]
  rfl

/-- A holder derives its term seed from the indicated cell. -/
theorem termSeed_eq {aes : Aes} {D : Coalition C} {table : HashSpec.QueryCache}
    {view : C.Party → C.Party → Parts C} {i : C.Party}
    {k : Seed × (C.Term → Seed) × (C.Party → Seed)}
    (hk : k ∈ simulateQ (cacheAnswer (C := C) table)
      (deriveKeys (hiddenHash (romHash C aes) D) .seedGen i (view i)))
    {T : C.Term} (hi : i ∈ C.holders T) : termSeed table view i T = k.2.1 T := by
  obtain ⟨y, hy, hv⟩ := term_cached aes D table (view i) k hk hi
  simpa only [termSeed, termInput, hy, Option.map_some, Option.getD_some, seedOfOutput] using hv

/-- The shared-key input encodes the shared terms in order using the operator's derived seeds. -/
theorem input_eq {aes : Aes} {D : Coalition C} {table : HashSpec.QueryCache}
    {view : C.Party → C.Party → Parts C} {i : C.Party}
    {k : Seed × (C.Term → Seed) × (C.Party → Seed)}
    (hk : k ∈ simulateQ (cacheAnswer (C := C) table)
      (deriveKeys (hiddenHash (romHash C aes) D) .seedGen i (view i))) (j : C.Party) :
    input table view i j = sharedKeysBytes .seedGen ((sharedTerms i j).map k.2.1) := by
  unfold input
  congr 1
  exact List.map_congr_left fun T hT => termSeed_eq hk ((of_decide_eq_true (List.mem_filter.1 hT).2 : i ∈ C.holders T ∧ j ∈ C.holders T).1)

/-- Reading an oracle answer that encodes a seed recovers the seed. -/
theorem seed_read (s : Seed) : seedOfOutput (outputOfSeed s) = s := by
  change Hash.Keccak.lanes4BytesEquiv.symm (Hash.Keccak.digestEquiv
    (Hash.Keccak.digestEquiv.symm (Hash.Keccak.lanes4BytesEquiv s))) = s
  exact (congrArg Hash.Keccak.lanes4BytesEquiv.symm
    (Hash.Keccak.digestEquiv.apply_symm_apply _)).trans
    (Hash.Keccak.lanes4BytesEquiv.symm_apply_apply _)

/-- The first honest holder's term cell carries the dealer seed for a term with a corrupt
holder. -/
theorem term_mem (D : Coalition C) (dealer : Tsig.Dealer C) (high : Seed)
    (view : C.Party → C.Party → Parts C) (T : C.Term) {j : C.Party} (hj : j ∈ D.1)
    (hT : j ∈ C.holders T) :
    (termInput view (coupleProgrammedFirstHonest D (C.holders T)) T, dealer.seeds T) ∈
      programCells D dealer.publicParam (coalitionKeys D dealer) high view := by
  refine List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_filterMap.2 ⟨T,
    by simp [Committee.terms], ?_⟩))
  cases h : C.parties.find? (fun k => decide (k ∈ D.1 ∧ k ∈ C.holders T)) with
  | none =>
    have := List.find?_eq_none.1 h j (List.mem_finRange j)
    simp [hj, hT] at this
  | some k =>
    have hheld := List.find?_some h
    simp only [decide_eq_true_eq] at hheld
    obtain ⟨hk, hkT⟩ := hheld
    simp [coalitionKeys, Tsig.Dealer.keys, hk, hkT, termInput, coupleProgrammedFirstHonest]

/-- For a pair with a corrupt operator, programming uses the honest receiver's view. -/
theorem pair_mem (D : Coalition C) (dealer : Tsig.Dealer C) (high : Seed)
    (view : C.Party → C.Party → Parts C) {i j : C.Party} (hi : i ∉ D.1) (hj : j ∈ D.1) :
    let h : i ≠ j := fun e => hi (e ▸ hj)
    let p := C.pairOf i j h
    (deriveBytes .seedGen .pair [(view i p.1.1).pair p.1.2, (view i p.1.2).pair p.1.1],
      (dealer.keys j).pairKey i) ∈ programCells D dealer.publicParam (coalitionKeys D dealer) high view := by
  have hij : i ≠ j := fun e => hi (e ▸ hj)
  refine List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.2
    ⟨j, List.mem_finRange j, List.mem_filterMap.2 ⟨i, List.mem_finRange i, ?_⟩⟩))
  simp [hj, hi, coalitionKeys]

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing.Echo
