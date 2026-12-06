module

public import ThresholdLeanXmssDkg.Proofs.Signing.ForgeryGame
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Programs

/-!
# The byte calls forwarded to the signing game

Each setup query uses the forger's own table.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing.QueryCount

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec PFunctor.FreeM

attribute [local instance] Classical.propDecidable
attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} (aes : Aes)

/-- A byte query forwarded by the forger's table handler. -/
def Forwarded (C : Committee) (x : HashInput) : Prop := ¬ ∃ q : SetupQuery C, setupBytes q = x

private theorem setupCharge_eq :
    (fun t => (setupCharge t : ℕ∞)) = fun t => ((if IsNetHash HashSpec t then 1 else 0 : ℕ) : ℕ∞) := by
  funext t
  cases t <;> simp [setupCharge, IsNetHash]

/-- A setup query, logged or unlogged, costs zero even on an empty table. -/
theorem byteCall_setup (logged : Bool) (q : SetupQuery C) (s : TableState C) :
    IsQueryBoundP ((byteCall logged (.inr (setupBytes q))).run s) (IsNetHash HashSpec) 0 := by
  have hit : ∃ r : SetupQuery C, setupBytes r = setupBytes q := ⟨q, rfl⟩
  cases logged <;>
    simp only [byteCall, hit, ite_true, tableCall, StateT.run_bind, StateT.run_mk, bind_assoc,
      StateT.run_pure, StateT.run_modify, Bool.false_eq_true, ite_false]
  all_goals
    refine isQueryBoundP_bind_zero _ _ ?_ (fun _ => isQueryBoundP_pure _ _ _)
    apply (isQueryBoundP_iff_cost_le _ _ _).2
    rw [← setupCharge_eq, Nat.cast_zero]
    exact cost_liftM_prob _

/-- The adversary pays at most one per byte call. The operators pay only on forwarded inputs. -/
theorem byteWorld_cost : WorldCost (byteWorld (C := C) aes) (fun x => if Forwarded C x then 1 else 0) := by
  have fwd (t : SetupSpec.Domain) (s : TableState C) :
      cost (fun t => (setupCharge t : ℕ∞)) ((forwardCall t).run s) ≤ setupCharge t :=
    StCost.cost_le (StCost.lift ((cost_query_le (spec := SetupSpec) t).trans le_rfl)) s
  have free (b : Bool) (q : SetupQuery C) (s : TableState C) :
      cost (fun t => (setupCharge t : ℕ∞)) ((byteCall b (.inr (setupBytes q))).run s) ≤ 0 := by
    rw [setupCharge_eq]
    simpa only [Nat.cast_zero] using
      (isQueryBoundP_iff_cost_le _ _ _).1 (byteCall_setup b q s)
  refine ⟨fun b n s => fwd (.inl n) s, fun x s => ?_, fun x s => ?_⟩
  all_goals by_cases h : ∃ q : SetupQuery C, setupBytes q = x
  · obtain ⟨q, rfl⟩ := h
    exact (free true q s).trans zero_le
  · simpa only [byteWorld, byteCall, h, ite_false, setupCharge, Nat.cast_one] using fwd (.inr x) s
  · obtain ⟨q, rfl⟩ := h
    exact (free false q s).trans zero_le
  · simpa only [byteWorld, byteCall, h, ite_false, Forwarded, not_false_eq_true, ite_true,
      setupCharge] using fwd (.inr x) s

/-- The forwarded calls of the stream world are exactly the non-setup byte calls. -/
theorem honestCharge_eq_indicator :
    honestCharge HashSpec C (fun x => if Forwarded C x then 1 else 0) =
      indicator (WorldCounted (hs := HashSpec) (C := C) (Forwarded C)) := by
  funext t
  rcases t with _ | x | _ <;> simp [honestCharge, indicator, WorldCounted]
  by_cases h : Forwarded C x <;> simp [h]

/-- In the reduction's stream world a lane or PRF costs at most one. Each setup primitive is free. -/
theorem hashCost (D : Coalition C) : HashCost (WorldCounted (hs := HashSpec) (Forwarded C))
    ((byteWorld aes).emulatedHash D) := by
  let H := romHash C aes
  have setup (q : SetupQuery C) (oa : OracleComp (unifSpec + HashSpec) Seed)
      (h : setupCall H q = some oa) :
      IsQueryBoundP (Dkg.liftStreams (C := C) oa) (WorldCounted (hs := HashSpec) (Forwarded C)) 0 := by
    rw [romHash_setup_eq aes q oa h]
    refine liftStreams_bound ((isQueryBoundP_map_iff _ _ _).2 ?_)
    exact (isQueryBoundP_query_iff _ _ _).2 fun hx => (hx ⟨q, rfl⟩).elim
  refine ⟨fun x => ?_, fun seed x => ?_, fun ph i j r => setup (.commit ph i j r) _ rfl,
    fun ph k p => setup (.derive ph k p) _ rfl, fun ph k => setup (.sharedKeys ph k) _ rfl,
    fun v => setup (.copy v) _ rfl, fun v => setup (.history v) _ rfl,
    fun s h => setup (.digest s h) _ rfl, fun t l v => setup (.coinKey t l v) _ rfl,
    fun k i => setup (.expand k i) _ rfl, fun p => setup (.voteSeed p) _ rfl,
    fun l r => setup (.voteTop l r) _ rfl, fun b t => setup (.voteBottom b t) _ rfl,
    fun name key ρ idx pos => ?_, fun _ h => h⟩
  · apply liftStreams_bound
    change IsQueryBoundP ((romHash C aes).lanes x) _ 1
    rw [romHash_lanes_eq]
    exact (isQueryBoundP_map_iff _ _ _).2 ((isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos)
  · apply liftStreams_bound
    change IsQueryBoundP ((romHash C aes).prf seed x) _ 1
    rw [romHash_prf_eq]
    exact (isQueryBoundP_map_iff _ _ _).2 ((isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos)
  · change IsQueryBoundP ((hiddenHash (romHash C aes) D).stream name key ρ idx pos) _ 0
    simp only [hiddenHash]
    split
    · exact (isQueryBoundP_query_iff _ _ _).2 fun h => (h : False).elim
    · apply liftStreams_bound
      rw [romHash_stream_eq]
      exact (isQueryBoundP_map_iff _ _ _).2 ((isQueryBoundP_query_iff _ _ _).2
        fun hx => (hx ⟨.streamKey key, rfl⟩).elim)

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing.QueryCount
