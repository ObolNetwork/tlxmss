module

public import ThresholdLeanXmssDkg.Proofs.Signing.ForgeryGame

/-!
# Honest operators in the quorum of a top session

The simulated and corrupt parts sum to the target.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

attribute [local instance] Tsig.digestAdd Tsig.digestZero Tsig.digestAddCommMonoid

variable {ι : Type} {hs : OracleSpec ι} {C : Committee}

/-! ## The honest operator of each quorum -/

/-- A quorum contains an honest operator because it has threshold size and the coalition is
smaller. -/
theorem honestSigners_ne_nil (D : Coalition C) (J : C.Quorum) : honestSigners D J ≠ [] := by
  have hcard : D.1.card < J.1.card := by
    have := D.2
    have := C.one_le_t
    rw [J.2]
    omega
  obtain ⟨j, hjJ, hjD⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  intro h
  have hmem : j ∈ honestSigners D J := by
    simp [honestSigners, Committee.parties, hjJ, hjD]
  rw [h] at hmem
  simp at hmem

/-! ## The sum of a simulated session -/

private theorem foldl_xor_eq_add (l : List Digest) (a : Digest) : l.foldl Tsig.xor a = a + l.sum :=
  Tsig.foldl_xor l a

private theorem nodup_honestSigners (D : Coalition C) (J : C.Quorum) : (honestSigners D J).Nodup :=
  (List.nodup_finRange C.n).filter _

/-- The part of the coalition at `x`, from its keys `corrupt`. -/
def coalitionPart (hash : Tsig.Hash C Id) (corrupt : C.Party → Option (Tsig.Keys C)) (J : C.Quorum)
    (root : Digest) (x : Tsig.Point) (j : C.Party) : Digest :=
  match corrupt j with
  | some keys => (Tsig.eval hash keys j J x (rootMessage root)).run
  | none => ⟨0, 0⟩

/-- The sum of the parts of an operator list is the sum over its finite set. -/
private theorem sum_filter_parties (p : C.Party → Prop) [DecidablePred p] (g : C.Party → Digest) :
    ((C.parties.filter fun j => decide (p j)).map g).sum = ∑ j ∈ Finset.univ.filter p, g j := by
  rw [Tsig.sum_map_filter, Tsig.sum_parties, Finset.sum_filter]
  simp only [decide_eq_true_eq]

/-- **The sum of a simulated session.** With a fixed hash, the parts of the honest operators from
`topSimulatedPart` and the parts that the coalition computes from its keys add up to `target`.
So a simulated session of an honest quorum and of a quorum with members of the coalition opens
the value of the dealer, as a real session does (`Tsig.combine_eval`). -/
theorem topSimulatedParts_combine (hash : Tsig.Hash C Id) (D : Coalition C)
    (corrupt : C.Party → Option (Tsig.Keys C)) (J : C.Quorum) (root : Digest)
    (pad : C.Party → Digest) (target : Digest) (x : Tsig.Point) :
    Tsig.combine J (fun j => if j ∈ D.1 then coalitionPart hash corrupt J root x j
      else (topSimulatedPart hash D corrupt J root pad target j x).run) = target := by
  set l := honestSigners D J with hl
  obtain ⟨last, hlast⟩ : ∃ last, l.getLast? = some last := by
    cases h : l.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp h) (honestSigners_ne_nil D J)
    | some last => exact ⟨last, rfl⟩
  have hsplit : l = l.dropLast ++ [last] := by
    have := List.dropLast_append_getLast? (l := l) last hlast
    exact this.symm
  have hnodup : (l.dropLast ++ [last]).Nodup := hsplit ▸ nodup_honestSigners D J
  have hnot : last ∉ l.dropLast := by
    have := (List.nodup_append.mp hnodup).2.2
    intro h
    exact this last h last (List.mem_singleton_self last) rfl
  have hknown : (coalitionParts hash D corrupt J root x).run =
      (C.parties.filter fun j => decide (j ∈ J.1 ∧ j ∈ D.1)).map (coalitionPart hash corrupt J root x) := by
    simp only [coalitionParts, List.idRun_mapM]
    congr 1
  have hpart : ∀ j, (topSimulatedPart hash D corrupt J root pad target j x).run =
      if j = last then target + ((coalitionParts hash D corrupt J root x).run.sum +
        (l.dropLast.map pad).sum) else pad j := by
    intro j
    simp only [topSimulatedPart, ← hl, hlast]
    split_ifs with h
    · simp [foldl_xor_eq_add, add_assoc]
    · rfl
  set coal := coalitionPart hash corrupt J root x
  set sim := fun j => (topSimulatedPart hash D corrupt J root pad target j x).run
  have hcoal : ∑ j ∈ J.1.filter (· ∈ D.1), coal j =
      ((C.parties.filter fun j => decide (j ∈ J.1 ∧ j ∈ D.1)).map coal).sum := by
    rw [sum_filter_parties (fun j => j ∈ J.1 ∧ j ∈ D.1)]
    congr 1
    ext j
    simp
  have hhonest : ∑ j ∈ J.1.filter (· ∉ D.1), sim j = (l.map sim).sum := by
    rw [hl, honestSigners, sum_filter_parties (fun j => j ∈ J.1 ∧ j ∉ D.1)]
    congr 1
    ext j
    simp
  have hdrop : l.dropLast.map sim = l.dropLast.map pad := by
    refine List.map_congr_left fun j hj => ?_
    have hne : j ≠ last := fun h => hnot (h ▸ hj)
    simp [sim, hpart j, hne]
  have hsum : (l.map sim).sum = (l.dropLast.map pad).sum + sim last := by
    conv_lhs => rw [hsplit]
    rw [List.map_append, List.sum_append, hdrop]
    simp
  rw [Tsig.combine_eq, ← Finset.sum_filter_add_sum_filter_not J.1 (· ∈ D.1)]
  have h₁ : ∑ j ∈ J.1.filter (· ∈ D.1), (if j ∈ D.1 then coal j else sim j) =
      ∑ j ∈ J.1.filter (· ∈ D.1), coal j :=
    Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_filter.mp hj).2]
  have h₂ : ∑ j ∈ J.1.filter (· ∉ D.1), (if j ∈ D.1 then coal j else sim j) =
      ∑ j ∈ J.1.filter (· ∉ D.1), sim j :=
    Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_filter.mp hj).2]
  rw [h₁, h₂, hhonest, hsum, hcoal]
  have hlast' : sim last = target + ((coalitionParts hash D corrupt J root x).run.sum +
      (l.dropLast.map pad).sum) := by
    simp [sim, hpart last]
  rw [hlast', hknown]
  set Sc := ((C.parties.filter fun j => decide (j ∈ J.1 ∧ j ∈ D.1)).map coal).sum
  set Pd := (l.dropLast.map pad).sum
  calc Sc + (Pd + (target + (Sc + Pd))) = target + ((Sc + Sc) + (Pd + Pd)) := by ac_rfl
    _ = target := by rw [Tsig.add_self, Tsig.add_self, add_zero, add_zero]

end ThresholdLeanXmss.Dkg.TreeGeneration
