module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.OpeningCount

/-!
# Logged openings and the honest cell of a header

A fresh answer is compared with the log and the possible honest values of its header.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing.Commitments

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {C : Committee}

/-- **Query log** of byte inputs and oracle answers. -/
abbrev Log := List (HashInput × HashOutput)

/-- **Two openings with a logged input.** A logged entry has another opening in the log
or among the honest cells for its header. This is the extraction event with lazy honest cells. -/
def Hit (extra : C.Party → C.Party → Log) (log : Log) : Prop :=
  ∃ e ∈ log, ∃ (j i : C.Party), ∃ f ∈ log ++ extra j i, ∃ r r' : List Seed,
    decodeCommit .seedGen j i e.1 = some r ∧ decodeCommit .seedGen j i f.1 = some r' ∧
    r ≠ r' ∧ seedOfOutput e.2 = seedOfOutput f.2

/-- Two openings in the log give a hit for any choice of extra honest entries. -/
theorem hit_of_twoOpenings (extra : C.Party → C.Party → Log) {log : Log}
    (h : TwoOpenings C log) : Hit extra log := by
  obtain ⟨e, he, f, hf, j, i, r, r', hd, hd', hr, hy⟩ := h
  exact ⟨e, he, j, i, f, List.mem_append_left _ hf, r, r', hd, hd', hr, hy⟩

/-- A commitment that decodes successfully equals the encoding of its decoded reveal. -/
theorem decode_bytes {j i : C.Party} {x : HashInput} {r : List Seed}
    (h : decodeCommit .seedGen j i x = some r) : x = commitBytes .seedGen j i r := by
  by_contra! hn
  by_cases hex : ∃ v, x = commitBytes .seedGen j i v
  · obtain ⟨v, rfl⟩ := hex
    rw [decodeCommit_commitBytes] at h
    cases h
    exact hn rfl
  · rw [decodeCommit_eq_none _ _ _ _ (not_exists.1 hex)] at h
    cases h

/-- When operator indices fit in a byte, a commitment input determines its sender and receiver. -/
theorem same_header (hn : C.n ≤ 256) {j i j' i' : C.Party} {x : HashInput} {r r' : List Seed}
    (h : decodeCommit .seedGen j i x = some r) (h' : decodeCommit .seedGen j' i' x = some r') :
    j = j' ∧ i = i' := by
  have he := setupBytes_injective (C := C) hn
    (show setupBytes (.commit .seedGen j i r) = setupBytes (.commit .seedGen j' i' r') from
      (decode_bytes h).symm.trans (decode_bytes h'))
  cases he
  exact ⟨rfl, rfl⟩

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing.Commitments
