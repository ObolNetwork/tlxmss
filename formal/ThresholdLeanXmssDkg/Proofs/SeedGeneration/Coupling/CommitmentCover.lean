module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.CommitmentWrites

/-!
# One unlogged input per commitment header

If all other inputs of the header are in the log, its contribution is bounded by the pairs of its
logged entries and one possible honest partner per entry.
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

/-- **Allowed input** for each commitment header. A header can have one designated unlogged
input. -/
abbrev Allowed (C : Committee) := Header C → Option HashInput
/-- **Coverage by the log**. Each filled commitment input occurs in the log or is the
designated input for its header. -/
def Covered (a : Allowed C) (s : TableState C) : Prop :=
  ∀ p x, x ∈ row s.table p → a p = some x ∨ ∃ e ∈ s.log, e.1 = x

/-- Retaining every designated input preserves coverage. -/
theorem cover_mono {a b : Allowed C} (h : ∀ p x, a p = some x → b p = some x)
    {s : TableState C} (hs : Covered a s) : Covered b s :=
  fun p x hx => (hs p x hx).imp_left (h p x)

private def entries (l : Log) (p : Header C) := l.filter (fun e => Names p e.1)

private theorem row_le (a : Allowed C) {s : TableState C} (hc : Covered a s) (p : Header C) :
    (row s.table p).ncard ≤ (entries s.log p).length + 1 := by
  let L := (entries s.log p).map Prod.fst ++ (a p).toList
  have hsub : row s.table p ⊆ (L.toFinset : Set HashInput) := by
    intro x hx
    apply List.mem_toFinset.2
    rcases hc p x hx with h | ⟨e,he,equal⟩
    · exact List.mem_append_right _ (by simp [h])
    · apply List.mem_append_left
      exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨he, by simpa [equal] using hx.1⟩, equal⟩
  calc _ ≤ (L.toFinset : Set HashInput).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = L.toFinset.card := Set.ncard_coe_finset _
    _ ≤ L.length := List.toFinset_card_le _
    _ ≤ _ := by simp [L]

private theorem sum_entries (hn : C.n ≤ 256) : ∀ l : Log,
    ∑ p : Header C, (entries l p).length ≤ l.length
  | [] => by simp [entries]
  | e :: l => by
    have eqn (p : Header C) : (entries (e::l) p).length =
        (entries l p).length + if Names p e.1 then 1 else 0 := by
      by_cases hx : Names p e.1 <;> simp [entries, hx]
    have hc : (Finset.univ.filter fun p : Header C => Names p e.1).card ≤ 1 :=
      Finset.card_le_one_iff.2 fun ha hb =>
        names_unique hn (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2
    simp only [eqn, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id, List.length_cons]
    exact Nat.add_le_add (sum_entries hn l) hc

private theorem choose_add (m n : ℕ) : m.choose 2 + n.choose 2 ≤ (m+n).choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    change m.choose 2 + (n + 1).choose 2 ≤ ((m+n)+1).choose 2
    rw [Nat.choose_succ_succ' n 1, Nat.choose_succ_succ' (m+n) 1]
    simp only [Nat.choose_one_right, Nat.reduceAdd]
    omega

private theorem sum_choose {ι : Type} (f : ι → ℕ) (S : Finset ι) :
    ∑ i ∈ S, (f i).choose 2 ≤ (∑ i ∈ S, f i).choose 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (Nat.add_le_add_left ih _).trans (choose_add _ _)

/-- At most one unlogged input per header suffices to bound same-header pairs by the pairs in
the log plus one partner per entry, when operator indices fit in a byte. -/
theorem pairs_le_log (hn : C.n ≤ 256) (a : Allowed C) (s : TableState C) (hc : Covered a s) :
    pairs C s.table ≤ (s.log.length + 1).choose 2 := by
  let f := fun p : Header C => (entries s.log p).length
  have hr (p : Header C) : (row s.table p).ncard.choose 2 ≤ f p + (f p).choose 2 := by
    simpa only [Nat.choose_succ_succ' _ 1, Nat.choose_one_right, f] using
      Nat.choose_le_choose 2 (row_le a hc p)
  calc pairs C s.table ≤ ∑ p, (f p + (f p).choose 2) := Finset.sum_le_sum fun p _ => hr p
    _ = _ := Finset.sum_add_distrib
    _ ≤ s.log.length + s.log.length.choose 2 := Nat.add_le_add (sum_entries hn _)
      ((sum_choose f _).trans (Nat.choose_le_choose 2 (sum_entries hn _)))
    _ = _ := by rw [Nat.choose_succ_succ' _ 1, Nat.choose_one_right]

/-- An unlogged fill is allowed only at the designated input of its header. -/
def Wrong (a : Allowed C) (x : HashInput) : Prop :=
  ∃ p, Names p x ∧ a p ≠ some x

private theorem cover_stream (aes : Aes) (a : Allowed C) (l : Bool)
    (t : (unifSpec + StreamWorld HashSpec C).Domain)
    (h : l = true ∨ ¬ CoupleOpenTargetQuery (Wrong a) t) :
    StateT.PreservesInv ((byteWorld (C := C) aes).streamCall l t) (Covered a) := by
  rcases t with n | x | x
  · exact StateT.PreservesInv.lift' _ _
  · change StateT.PreservesInv (byteCall l (.inr x)) (Covered a)
    by_cases hset : ∃ q : SetupQuery C, setupBytes q = x
    · intro s hs z hz p y hy
      obtain ⟨_,hother,hlog⟩ := coupleOpen_byteCall_support l x hset s z hz
      by_cases he : y = x
      · subst y
        rcases h with rfl | hh
        · exact .inr ⟨(x,z.1), by simp [hlog], rfl⟩
        · exact .inl (by_contra fun hn => hh ⟨p,hy.1,hn⟩)
      · rcases hs p y ⟨hy.1, by rw [← hother y he]; exact hy.2⟩ with ha | ⟨e,hm,hx⟩
        · exact .inl ha
        · exact .inr ⟨e, by rw [hlog]; split_ifs; exact List.mem_append_left _ hm; exact hm, hx⟩
    · simp only [byteCall, hset, ite_false]
      exact StateT.PreservesInv.lift' _ _
  · intro s hs z hz
    simp only [ForgerWorld.streamCall, StateT.run_mk, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨_,_,rfl⟩ := hz
    exact hs

/-- Logging the adversary's calls preserves coverage. -/
theorem cover_adv (aes : Aes) (a : Allowed C) {α : Type}
    (oa : OracleComp (unifSpec + StreamWorld HashSpec C) α) :
    StateT.PreservesInv ((byteWorld (C := C) aes).roles.adversary oa) (Covered a) :=
  OracleComp.simulateQ_run_preservesInv _ _ (fun t => cover_stream aes a true t (.inl rfl)) oa

/-- Honest calls preserve coverage when they avoid every commitment input outside the
designated inputs. -/
theorem cover_hon (aes : Aes) (a : Allowed C) {α : Type}
    (oa : OracleComp (unifSpec + StreamWorld HashSpec C) α)
    (h : IsQueryBoundP oa (CoupleOpenTargetQuery (Wrong a)) 0) :
    StateT.PreservesInv ((byteWorld (C := C) aes).roles.honest oa) (Covered a) :=
  preservesInv_simulateQ_of_bound _ _ _ (fun t ht => cover_stream aes a false t (.inr ht)) oa h

/-- Programming the derived keys preserves commitment coverage. -/
theorem cover_program (aes : Aes) (D : Coalition C) (a : Allowed C) (param : PublicParam)
    (coalition : C.Party → Option (Tsig.Keys C)) (high : Seed) (view : C.Party → C.Party → Parts C)
    (s : TableState C) (hs : Covered a s) :
    Covered a (programKeys (byteWorld aes) D param coalition high view s) := by
  obtain ⟨hl, ht⟩ := program_commit aes D param coalition high view s
  intro p x hx
  obtain ⟨r,hr⟩ := hx.1
  rw [hl]
  exact hs p x ⟨hx.1, by rw [← ht x ⟨_,_,r,hr⟩]; exact hx.2⟩

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing.Commitments
