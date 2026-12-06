module

public import ThresholdLeanXmssTest.Dkg.Merkle

/-!
# Exact hash calls in the simulated operators' clear evaluation

Every batch instruction succeeds in the clear.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing.QueryCount

open ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open OracleComp OracleSpec

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} {E : Type} (aes : Aes) (D : Coalition C)
  (seeds : C.Term → Seed) (circuits : RowCircuits) (size : ℕ) (p : PublicParam) (tree : Tree)
abbrev ClearQueries.H := (hiddenHash (romHash C aes) D).toHash

open ClearQueries (H)
abbrev ClearQueries.fullProgram := treeGen (C := C) circuits size p tree (2 ^ LAYER_HEIGHT)

open ClearQueries (fullProgram)

private theorem liveStep (i : Instr GenPub) (hi : i ∈ fullProgram (C := C) circuits size p tree)
    (s : ClearState GenPub) (live : s.failed = false) :
    Tracks (worldCharge C) (i.clearStep (H aes D) seeds none s)
      fun st n => st.failed = false ∧ n = instrCalls C i := by
  simp only [Instr.clearStep, live, Bool.false_eq_true, ite_false]
  cases i with
  | input b select =>
    simp only [Instr.clear, pure_bind, bind_assoc]
    refine Tracks.bind (Q := fun _ n => n = b.points.length * C.terms.length) ?_ ?_
    · simpa using exactCalls_mapM (Tsig.F (H aes D) seeds) (fun _ => C.terms.length) (F_exact aes D seeds) b.points
    · intro _ n hn
      exact tracks_pure _ ⟨live, (Nat.add_zero n).trans hn⟩
  | «public» f =>
    rcases List.mem_append.mp hi with hb | hroot
    · rcases mem_ceremonyProgram hb with ⟨_, _, he⟩ | he | he | he | he | he <;> contradiction
    · obtain rfl := Instr.public.inj (List.mem_singleton.mp hroot)
      simp only [Instr.clear, simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind, Option.map_some]
      refine Tracks.bind (root_exact aes D _ _ _ _) ?_
      intro _ n hn
      exact tracks_pure _ ⟨live, (Nat.add_zero n).trans hn⟩
  | and =>
    simp only [Instr.clear, pure_bind]
    split <;> exact tracks_pure _ ⟨live, rfl⟩
  | out | rerand | check => exact tracks_pure _ ⟨live, rfl⟩
  | «open» store => exact tracks_pure _ ⟨rfl, rfl⟩

private theorem liveProgram (prog : Program GenPub) (s : ClearState GenPub) (live : s.failed = false)
    (h : ∀ i ∈ prog, i ∈ fullProgram (C := C) circuits size p tree) :
    Tracks (worldCharge C) (prog.clearFrom (H aes D) seeds none s)
      fun st n => st.failed = false ∧ n = (prog.map (instrCalls C)).sum := by
  induction prog generalizing s with
  | nil => exact tracks_pure _ ⟨live,rfl⟩
  | cons i tail ih =>
    simp only [Program.clearFrom, List.foldlM_cons, List.map_cons, List.sum_cons]
    refine Tracks.bind (liveStep aes D seeds circuits size p tree i (h _ List.mem_cons_self) s live) ?_
    rintro st n ⟨hl, hn⟩
    refine (ih st hl (fun j hj => h _ (List.mem_cons_of_mem _ hj))).weaken ?_
    rintro z m ⟨hz,hm⟩
    exact ⟨hz, congrArg₂ (· + ·) hn hm⟩

/-- The clear evaluation in the actual simulator always makes a full PRF pass and computes a root. -/
theorem simulatedParties_exact [Field E] [Algebra Bit E] (K : Constants C E) (settings : Settings)
    (hs : 0 < settings.batchSize) (top : GenTree) (keys : C.Party → Option (Tsig.Keys C))
    (session : ℕ) :
    ExactCalls (worldCharge C)
      (simulatedCeremonyParties (hiddenHash (romHash C aes) D) K circuits settings D seeds top keys session tree)
      (genPoints * C.terms.length + (2 * 2 ^ LAYER_HEIGHT - 1)) := by
  unfold simulatedCeremonyParties Program.clear
  refine Tracks.bind (liveProgram aes D seeds circuits settings.batchSize _ tree _ _ rfl (fun _ hi => hi)) ?_
  rintro st n ⟨_, hn⟩
  exact tracks_pure _ ((Nat.add_zero n).trans (hn.trans (treeGen_sum_of_pos circuits hs _ tree)))

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing.QueryCount
