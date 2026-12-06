module

public import ThresholdLeanXmssTest.Dkg.SoloNet
public import ThresholdLeanXmssTest.Dkg.Merkle

/-!
# Charges of a completed run through the forger's table

Every external byte query costs one, even when a previous call had the same input.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing.QueryCount

open ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography
open EthLib.Cryptography.HashSig (HashSpec)
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

variable {C : Committee} (aes : Aes)

/-- An external byte call in the signing oracle of the reduction. -/
def byteCharge (t : SetupSpec.Domain) : ℕ := if IsNetHash HashSpec t then 1 else 0

/-- In both roles the actual byte table forwards each non-setup byte query exactly once. -/
theorem streamCall_exact (b : Bool) (t : (unifSpec + StreamWorld HashSpec C).Domain) (s : TableState C) :
    ExactCalls byteCharge (((byteWorld aes).streamCall b t).run s) (worldCharge C t) := by
  by_cases h : WorldCounted (hs := HashSpec) (Forwarded C) t
  · rw [worldCharge, ite_eq_left h]
    rcases t with n | x | cell
    · exact False.elim h
    · change ¬ ∃ q : SetupQuery C, setupBytes q = x at h
      change ExactCalls byteCharge ((byteCall b (.inr x)).run s) 1
      simp only [byteCall, h, ite_false, forwardCall, StateT.run_lift]
      refine ExactCalls.bind (n := 1) (m := 0) (tracks_query _ fun _ => ?_) (fun _ => tracks_pure _ rfl)
      simp [byteCharge, IsNetHash]
    · exact False.elim h
  · rw [worldCharge, ite_eq_right h]
    exact exact_zero_of_bound _ (by simpa only [h, ite_false] using streamCall_bound aes b t s)

/-- The table preserves the entire output and charge postcondition of an honest computation. -/
theorem honestTracks_table : HonestTracks (worldCharge C) byteCharge (byteWorld aes).roles := by
  intro β oa P h s
  refine (tracks_state_simulate _ (streamCall_exact aes false) oa s).weaken ?_
  rintro z _ ⟨p,ho,rfl⟩
  rw [← ho]
  exact h p

/-- Every local oracle in the byte and stream world has a reply. -/
theorem stream_answers (t : (unifSpec + StreamWorld HashSpec C).Domain) :
    Nonempty ((unifSpec + StreamWorld HashSpec C) t) := by
  rcases t with n | x | cell <;> infer_instance

/-- Each network round of the honest forger costs zero external calls. -/
theorem silent_round (E : Type) (st : Unit) (sent : C.Party → C.Party → Option (Msg E)) (s : TableState C) :
    ExactCalls byteCharge (((byteWorld aes).roles.adversary
      ((liftNet (honestNet : NetAdversary HashSpec C E)).round st sent)).run s) 0 := tracks_pure _ rfl

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing.QueryCount
