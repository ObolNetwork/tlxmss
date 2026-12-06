module

public import ThresholdLeanXmssDkg.Proofs.Mpc.ByteOracle.HopHonest

/-!
# Keyed byte calls of the auxiliary oracle

Relabeling held keys preserves the query budget for an auxiliary answer by name.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS
attribute [local instance] Classical.propDecidable

variable {C : Committee} {E : Type}

/-- A computation by name has the counted calls that its calls stand for, with the table `v`. -/
private theorem isQueryBoundP_of_simulateQ_namedImpl {Q : Type} (cell : Seed → Q → HashInput)
    (v : KeyName C → Seed) {P : (unifSpec + StreamWorld HashSpec C).Domain → Prop} {β : Type}
    (g : OracleComp (NamedWorld C Q) β) {n : ℕ}
    (h : IsQueryBoundP (simulateQ (namedImpl cell v) g) P n) :
    IsQueryBoundP g (fun t => P (namedQuery cell v t)) n := by
  induction g using OracleComp.inductionOn generalizing n with
  | pure a => exact isQueryBoundP_pure _ _ _
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map] at h
    rw [isQueryBoundP_query_bind_iff]
    rcases t with m | t | x | x <;>
    · simp only [namedImpl] at h
      change IsQueryBoundP (liftM (OracleSpec.query (spec := unifSpec + StreamWorld HashSpec C) _) >>= _)
        _ _ at h
      rw [isQueryBoundP_query_bind_iff] at h
      exact ⟨h.1, fun u => ih u (h.2 u)⟩

/-- A byte call of the world with the stream oracle. -/
private theorem isNetHash_liftStreams {α : Type} {oa : OracleComp (unifSpec + HashSpec) α} {n : ℕ}
    (h : IsQueryBoundP oa (IsNetHash HashSpec) n) :
    IsQueryBoundP (Dkg.liftStreams (C := C) oa) (WorldCounted (hs := HashSpec) (C := C) fun _ => True)
      n := by
  refine liftStreams_bound (h.of_imp fun t ht => ?_)
  rcases t with _ | _
  · exact ht.elim
  · trivial

section Named

variable (aes : Aes) (D : Coalition C) (p : KeyName C → Seed)

variable {F : MpcFamily C} in
/-- **Auxiliary answer bound**. An answer by name makes at most `answer` byte calls at keyed
cells outside `Fs`. -/
def AuxHonestCalls (X : KeyedAux HashSpec F) (answer : ℕ) (Fs : Finset Seed) : Prop :=
  ∀ held state z, IsQueryBoundP (namedAnswer aes D Finset.univ p X held state z)
    (KeyedByte (C := C) (keyCell (C := C)) Fs) answer

variable {F : MpcFamily C} in
/-- Mapping an answer by name to the byte oracle preserves its byte calls and changes only the
held keys, so the same budget applies. -/
theorem auxHonestCalls (X : KeyedAux HashSpec F) (answer : ℕ)
    (hanswer : ∀ held state x, IsQueryBoundP ((X.toAux (romHash C aes).toHash).answer held state x)
      (IsNetHash HashSpec) answer) (Fs : Finset Seed) :
    AuxHonestCalls aes D p X answer Fs := by
  intro held state z
  have e := simulateQ_namedImpl_namedAnswer aes D Finset.univ p p X held state z
  have hb : IsQueryBoundP (simulateQ (namedImpl keyCell p) (namedAnswer aes D Finset.univ p X held
      state z)) (WorldCounted (hs := HashSpec) (C := C) fun _ => True) answer := by
    rw [e]
    exact isNetHash_liftStreams (hanswer _ _ _)
  refine (isQueryBoundP_of_simulateQ_namedImpl keyCell p _ hb).of_imp fun t ht => ?_
  rcases t with _ | ((x | _) | _)
  · exact ht.elim
  · trivial
  · exact ht.elim
  · exact ht.elim

end Named

end ThresholdLeanXmss.Mpc
