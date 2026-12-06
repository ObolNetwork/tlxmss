module

public import ThresholdLeanXmssDkg.Proofs.ReductionBudget.BatchCalls
public import ThresholdLeanXmssDkg.Proofs.ReductionBudget.HashCalls

/-!
# Forwarded calls of the two evaluations of tree generation

The clear evaluation and each operator evaluation use one input pass and one public Merkle root.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing.QueryCount

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable
attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} {E P : Type}
variable (aes : Aes) (D : Coalition C)
/-- The program hash with hidden stream calls for keys outside the coalition. -/
abbrev countedProgramHash := hiddenHash (romHash C aes) D
/-- The queries of the program that reach the byte oracle. -/
abbrev forwardedProgramQuery := WorldCounted (hs := HashSpec) (C := C) (Forwarded C)
/-- **The Merkle root budget** counts one hash per leaf and one per internal node of a full
binary tree. -/
abbrev rootHashBudget := 2 * 2 ^ LAYER_HEIGHT - 1

private def laneQuery (_ : Array UInt64) : Prop := True

private theorem publicRoot (p : PublicParam) (layer : Layer) (ends : ℕ → Vector Digest V) (j : ℕ) :
    IsQueryBoundP (Tsig.treeRoot (publicHash (C := C)) p layer ends j) laneQuery rootHashBudget := by
  have lane (x : Array UInt64) : IsQueryBoundP ((publicHash (C := C)).lanes x) laneQuery 1 :=
    (isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos
  have h := Merkle.isQueryBoundP_node (leaves := fun e => otsLeafHash (publicHash (C := C)).lanes
      p layer (UInt32.ofNat e) (ends e)) (hash := nodeHash (publicHash (C := C)).lanes p layer)
    (c := 1) (fun _ => isQueryBoundP_th lane _ _ _) (fun _ _ _ => isQueryBoundP_th lane _ _ _)
    ⟨LAYER_HEIGHT, j⟩
  exact h.mono (by dsimp only [rootHashBudget]; omega)

private theorem publicBound (circuits : RowCircuits) (size : ℕ) (p : PublicParam) (tree : Tree)
    (count : ℕ) (f : GenPub → OracleComp PublicSpec (Option GenPub))
    (h : Instr.public f ∈ treeGen (C := C) circuits size p tree count) (pub : GenPub) :
    IsQueryBoundP (simulateQ (publicImpl (countedProgramHash aes D).toHash) (f pub)) (forwardedProgramQuery (C := C)) rootHashBudget := by
  rcases List.mem_append.mp h with hb | hroot
  · rcases mem_ceremonyProgram hb with ⟨_, _, he⟩ | he | he | he | he | he <;> contradiction
  · obtain rfl := Instr.public.inj (List.mem_singleton.mp hroot)
    refine isQueryBoundP_simulateQ_of_step _ laneQuery _ (fun t => ?_) _ _ ?_
    · rw [ite_eq_left (show laneQuery t from trivial)]
      exact (hashCost aes D).lanes t
    · dsimp only
      apply IsQueryBoundP.mono _ (Nat.add_zero rootHashBudget).le
      apply isQueryBoundP_bind (n := rootHashBudget) (m := 0)
      · exact publicRoot (C := C) p _ _ _
      · exact fun _ _ => isQueryBoundP_pure _ _ _

private theorem clearStep (seeds : C.Term → Seed) (i : Instr P) (s : ClearState P)
    (hp : ∀ f, i = .public f → ∀ p,
      IsQueryBoundP (simulateQ (publicImpl (countedProgramHash aes D).toHash) (f p)) (forwardedProgramQuery (C := C)) rootHashBudget) :
    IsQueryBoundP (Instr.clearStep (countedProgramHash aes D).toHash seeds none s i) (forwardedProgramQuery (C := C)) (instrCalls C i) := by
  unfold Instr.clearStep
  split
  · exact isQueryBoundP_pure _ _ _
  · refine (isQueryBoundP_bind (n := instrCalls C i) (m := 0) ?_ fun r _ => ?_).mono (Nat.add_zero _).le
    · cases i with
      | input b select =>
        simp only [Instr.clear, pure_bind]
        exact (isQueryBoundP_bind (m := 0) (ThresholdLeanXmss.Dkg.isQueryBoundP_mapM _
          (fun _ => C.terms.length) (F_cost (hashCost aes D) seeds) _) fun _ _ =>
          isQueryBoundP_pure _ _ _).mono (by simp [instrCalls])
      | «public» f =>
        exact (isQueryBoundP_bind (m := 0) (hp f rfl s.pub) fun _ _ => isQueryBoundP_pure _ _ _).mono
          (Nat.add_zero _).le
      | _ => exact isQueryBoundP_pure _ _ _
    · cases r <;> exact isQueryBoundP_pure _ _ _

private theorem clearProgram (seeds : C.Term → Seed) :
    ∀ (program : Program P) (s : ClearState P),
      (∀ f, Instr.public f ∈ program → ∀ p,
        IsQueryBoundP (simulateQ (publicImpl (countedProgramHash aes D).toHash) (f p)) (forwardedProgramQuery (C := C)) rootHashBudget) →
      IsQueryBoundP (program.clearFrom (countedProgramHash aes D).toHash seeds none s) (forwardedProgramQuery (C := C))
        (program.map (instrCalls C)).sum
  | [], _, _ => isQueryBoundP_pure _ _ _
  | i :: tail, s, h => by
    simp only [Program.clearFrom, List.foldlM_cons, List.map_cons, List.sum_cons]
    refine isQueryBoundP_bind (clearStep aes D seeds i s fun f eq => h f (eq ▸ List.mem_cons_self)) fun t _ =>
      clearProgram seeds tail t fun f hf => h f (List.mem_cons_of_mem _ hf)

variable [Field E] [Algebra Bit E] (K : Constants C E) (circuits : RowCircuits) (settings : Settings)

/-- The computation creating the simulated operators uses one clear input pass and one root. -/
theorem simulatedParties_bound (seeds : C.Term → Seed) (top : GenTree)
    (keys : C.Party → Option (Tsig.Keys C)) (session : ℕ) (tree : Tree) :
    IsQueryBoundP (simulatedCeremonyParties (countedProgramHash aes D) K circuits settings D seeds top keys session tree)
      (forwardedProgramQuery (C := C)) (genPoints * C.terms.length + rootHashBudget) := by
  unfold simulatedCeremonyParties Program.clear
  refine (isQueryBoundP_bind (m := 0) (clearProgram aes D seeds _ _ (publicBound aes D _ _ _ _ _))
    fun _ _ => isQueryBoundP_pure _ _ _).mono ?_
  rw [Nat.add_zero]
  exact treeGen_sum _ _ _ _

/-- The individual emulated operator uses at most one PRF per point and term, plus one root. -/
theorem emulatedParty_bound (shifts : List (List Bit)) (session : ℕ) (i : C.Party)
    (keys : Option (Tsig.Keys C)) (tree : Tree) :
    IsQueryBoundP (emulatedCeremonyParty (countedProgramHash aes D) K circuits settings D shifts session i keys tree).run
      (PartyCounted (hs := HashSpec) (E := E) (Forwarded C)) (genPoints * C.terms.length + rootHashBudget) := by
  cases keys with
  | none => exact isQueryBoundP_pure _ _ _
  | some key =>
    unfold emulatedCeremonyParty Program.party
    refine optionT_bind_bound (m := 0) (runFrom_bound
      (program_execBound _ K settings.mode _ (instrCalls C) _ fun i hi => ?_) _) (fun s => ?_)
      (by rw [Nat.add_zero]; exact treeGen_sum _ _ _ _)
    · cases i with
      | «public» f =>
        simp only [Instr.exec]
        refine (execBound_bind execBound_get fun s => execBound_bind (m := 0) (execBound_party
          (localStep_bound (publicBound aes D _ _ _ _ _ f hi s.pub))) fun out => ?_).mono
          (by simp [instrCalls])
        cases out
        · exact execBound_failure
        · exact execBound_set _
      | input b f => exact batchStep_bound K aes D _ _ (.input b f) (fun _ => nofun)
      | and => exact batchStep_bound K aes D _ _ (.and) (fun _ => nofun)
      | out => exact batchStep_bound K aes D _ _ (.out) (fun _ => nofun)
      | rerand => exact batchStep_bound K aes D _ _ (.rerand) (fun _ => nofun)
      | check => exact batchStep_bound K aes D _ _ (.check) (fun _ => nofun)
      | «open» f => exact batchStep_bound K aes D _ _ (.open f) (fun _ => nofun)
    · split <;> exact isQueryBoundP_pure _ _ _

omit [Field E] [Algebra Bit E] in
/-- Only a top vote hashes the leaves. The tagged vote itself is local to the reduction. -/
theorem vote_bound (p : PublicParam) (tree : Tree) (g : GenTree) :
    IsQueryBoundP (genVote (countedProgramHash aes D) p tree g) (forwardedProgramQuery (C := C)) (2 ^ LAYER_HEIGHT) := by
  cases tree with
  | bottom b => exact ((hashCost aes D).voteBottom _ _).mono (Nat.zero_le _)
  | top =>
    unfold genVote topLeaves
    exact (isQueryBoundP_bind (EthLib.Cryptography.Xmss.isQueryBoundP_ofFnInOrder (n := 1) _ _
      fun _ => otsLeafHash_cost _ (hashCost aes D).lanes _ _ _ _) fun _ _ =>
        (hashCost aes D).voteTop _ _).mono (by simp)

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing.QueryCount
