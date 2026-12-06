module

public import ThresholdLeanXmssDkg.Proofs.Mpc.ByteOracle.HopIdeal

/-!
# The byte world and the world of `streamAccepts`

A computation with no stream call has the same result and the same byte table in the byte world and
in the world of `streamAccepts`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {C : Committee} {E : Type}

/-- Increasing the query budget can only increase the ideal seed phase error bound. -/
theorem seedPhaseIdealCountedError_le_of_le {qPhase q : ℕ} (hq : qPhase ≤ q) :
    seedPhaseIdealCountedError C qPhase ≤ seedPhaseIdealCountedError C q := by
  unfold seedPhaseIdealCountedError
  have h : C.n * C.n * (qPhase + C.n * C.n) ≤ C.n * C.n * (q + C.n * C.n) :=
    Nat.mul_le_mul_left _ (by omega)
  gcongr

section Transport

variable (aes : Aes)

/-- **The byte world on a computation with no stream call** has the result and the byte table of
the world of `streamAccepts`. -/
theorem run_byteKeyImpl_noStream {α : Type} (oa : OracleComp (unifSpec + StreamWorld HashSpec C) α)
    (h : Reach NoStreamQuery (fun _ => True) oa) (s : KeyState C) (w : (StreamInput C →ₒ Bit).QueryCache) :
    (fun z => (z.1, z.2.hash)) <$> (simulateQ (byteKeyImpl aes) oa).run s =
      (fun z => (z.1, z.2.1)) <$> (simulateQ worldImpl oa).run (s.hash, w) := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind t k ih =>
    obtain ⟨ht, hk⟩ : NoStreamQuery t ∧ ∀ u, Reach NoStreamQuery (fun _ => True) (k u) := h
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map, StateT.run_bind, map_bind]
    rcases t with m | x | x
    · simp only [byteKeyImpl, worldImpl, StateT.run_lift, bind_assoc, pure_bind]
      exact bind_congr fun u => ih u (hk u) s
    · simp only [byteKeyImpl, keyHashStep, worldImpl, StateT.run_mk, bind_map_left]
      exact bind_congr fun r => ih r.1 (hk r.1) _
    · exact ht.elim

/-- **Byte-world flag handler**. A stream reads its byte cell, and a byte query at the stream
cell of a designated hidden value raises the flag. -/
def byteFlagImpl (Hid : KeyName C → Prop) (val : KeyName C → Seed) :
    QueryImpl (unifSpec + StreamWorld HashSpec C)
      (StateT Bool (OracleComp (unifSpec + StreamWorld HashSpec C))) := fun t =>
  match t with
  | .inl n => StateT.lift (query (spec := unifSpec + StreamWorld HashSpec C) (.inl n))
  | .inr (.inl x) => StateT.mk fun b =>
      (fun r => (r, b || hitBool Hid val (.inr (.inl x)))) <$>
        query (spec := unifSpec + StreamWorld HashSpec C) (.inr (.inl x))
  | .inr (.inr x) => StateT.lift ((fun r => aes.eval (aesKeyOf r) x.2) <$>
      query (spec := unifSpec + StreamWorld HashSpec C) (.inr (.inl (streamCell (C := C) x.1.2))))

/-- The byte world as calls makes no stream call. -/
theorem reach_byteFlagImpl (Hid : KeyName C → Prop) (val : KeyName C → Seed) {α : Type}
    (oa : OracleComp (unifSpec + StreamWorld HashSpec C) α) (b : Bool) :
    Reach NoStreamQuery (fun _ => True) ((simulateQ (byteFlagImpl aes Hid val) oa).run b) := by
  induction oa using OracleComp.inductionOn generalizing b with
  | pure a => exact reach_pure trivial
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map, StateT.run_bind]
    rcases t with m | x | x
    · simp only [byteFlagImpl, StateT.run_lift, bind_assoc, pure_bind]
      exact reach_query_bind _ _ trivial fun u => ih u b
    · simp only [byteFlagImpl, StateT.run_mk, bind_map_left]
      exact reach_query_bind _ _ trivial fun u => ih u _
    · simp only [byteFlagImpl, StateT.run_lift, bind_assoc, pure_bind, bind_map_left]
      exact reach_query_bind _ _ trivial fun u => ih _ b

/-- Starting with a common byte table, the flag handler gives the same result, flag and byte
table as the byte world with the hit flag. -/
theorem run_byteFlagImpl (Hid : KeyName C → Prop) (val : KeyName C → Seed) {α : Type}
    (oa : OracleComp (unifSpec + StreamWorld HashSpec C) α) (s1 s2 : KeyState C)
    (h : s1.hash = s2.hash) (b : Bool) :
    (fun w => (w.1.1, w.1.2, w.2.hash)) <$>
        (simulateQ (byteKeyImpl aes) ((simulateQ (byteFlagImpl aes Hid val) oa).run b)).run s1 =
      (fun w => (w.1, w.2.2, w.2.1.hash)) <$> (simulateQ (hitImpl aes Hid val) oa).run (s2, b) := by
  induction oa using OracleComp.inductionOn generalizing s1 s2 b with
  | pure a => simp [h]
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map, StateT.run_bind, map_bind]
    rcases t with m | x | x
    · simp only [byteFlagImpl, hitImpl, byteKeyImpl, StateT.run_lift, StateT.run_mk, bind_assoc,
        pure_bind, simulateQ_bind, simulateQ_HasQuery_query, StateT.run_bind, bind_map_left,
        map_bind, hitBool, Bool.or_false, simulateQ_pure, StateT.run_pure]
      exact bind_congr fun u => ih u s1 s2 h b
    · simp only [byteFlagImpl, hitImpl, byteKeyImpl, keyHashStep, StateT.run_mk,
        simulateQ_HasQuery_query, simulateQ_map, bind_map_left, StateT.run_map, h]
      exact bind_congr fun r => ih r.1 _ _ (by rfl) _
    · simp only [byteFlagImpl, hitImpl, byteKeyImpl, keyHashStep, StateT.run_mk, StateT.run_lift,
        bind_assoc, pure_bind, simulateQ_bind, simulateQ_HasQuery_query, StateT.run_bind,
        bind_map_left, h, hitBool, Bool.or_false, simulateQ_pure, StateT.run_pure]
      exact bind_congr fun r => ih _ _ _ (by rfl) _

end Transport

end ThresholdLeanXmss.Mpc
