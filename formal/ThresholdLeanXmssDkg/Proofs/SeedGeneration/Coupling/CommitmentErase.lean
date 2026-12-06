module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.CommitmentWrites

/-!
# Omitting the unsent commitment to the operator itself

The commit outbox ignores that one answer.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing.Commitments

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal
attribute [local instance] Classical.propDecidable
attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS sampleSeeds samplePairKeys
variable {C : Committee} {E α γ : Type}

private def Safe (K : α → Obs C Bool) : Prop := ∀ a x, CoupleOpenCommitInput (C := C) x →
  Deferred x (K a)

private def Same (m n : SetupM C α) : Prop := ∀ K : α → Obs C Bool, Safe K →
  ∀ s c, after m K s c =ᵈ after n K s c

private theorem same_refl (m : SetupM C α) : Same m m := fun _ _ _ _ => .rfl

private theorem same_bind {m n : SetupM C α} {f g : α → SetupM C γ}
    (hm : Same m n) (hf : ∀ a, Same (f a) (g a)) (hr : ∀ a, Reads (f a)) :
    Same (m >>= f) (n >>= g) := by
  intro K hK s c
  rw [after_bind, after_bind]
  exact (hm _ (fun a x hx => hr a x hx K (fun b => hK b x hx)) s c).trans
    (after_congr n (fun a t u => hf a K hK t u) s c)

private theorem discard (x : HashInput)
    (K : Obs C Bool) (hK : Deferred x K) (s : TableState C) (c : HashSpec.QueryCache) :
    after (tableCall x) (fun _ => K) s c =ᵈ K s c := by
  simp only [after, tableCall, StateT.run_mk, simulateQ_bind, StateT.run_bind,
    simulateQ_romImpl_liftM_run, simulateQ_pure, StateT.run_pure, bind_map_left, pure_bind,
    randomOracle.run_eq, bind_assoc]
  cases he : s.table x with
  | some v => simp
  | none => exact (hK s c he).symm

variable (aes : Aes) (D : Coalition C)

private theorem step_self_val (i : C.Party) (own : Parts C) (before rest : List Seed)
    (v : Seed) (h : before.length = i.val) :
    commitStep (E := E) aes D i own (before ++ v :: rest) =
      commitStep aes D i own (before ++ zeroSeed :: rest) := by
  suffices he : commitOutbox (E := E) i (before ++ v :: rest) =
      commitOutbox i (before ++ zeroSeed :: rest) by simp only [commitStep, he]
  funext j
  by_cases hj : j = i
  · simp [commitOutbox, hj]
  · have hn : j.val ≠ before.length := fun e => hj (Fin.ext (e.trans h))
    by_cases hl : j.val < before.length
    · simp only [commitOutbox, hj, ite_false, List.getD_append _ _ _ _ hl]
    · have hz : before.length ≤ j.val := by omega
      have he : j.val - before.length = (j.val - before.length - 1) + 1 := by omega
      simp only [commitOutbox, hj, ite_false, List.getD_append_right _ _ _ _ hz]
      rw [he, List.getD_cons_succ, List.getD_cons_succ]

private def call (erase : Bool) (i : C.Party) (own : Parts C) (j : C.Party) : SetupM C Seed :=
  if erase ∧ i = j then pure zeroSeed else
    seedOfOutput <$> (tableCall (commitBytes .seedGen i j (revealTo .seedGen own i j)) : SetupM C _)

include aes D in
private theorem reads_calls (erase : Bool) (i : C.Party) (own : Parts C) (l : List C.Party) :
    Reads (l.mapM (call erase i own)) := by
  apply (reads_closed aes D).mapList
  intro j
  unfold call
  split_ifs
  · exact reads_pure _
  · rw [← honest_commit_eq D aes]
    exact reads_simulate _ _ _

private theorem local_same (i : C.Party) (own : Parts C) :
    ∀ (l : List C.Party) (before : List Seed)
      (_ : ∀ (k : ℕ) (hk : k < l.length), (l[k]).val = before.length + k),
      Same (l.mapM (call false i own) >>= fun rest =>
        pure (commitStep (E := E) aes D i own (before ++ rest)))
        (l.mapM (call true i own) >>= fun rest =>
        pure (commitStep aes D i own (before ++ rest)))
  | [], _, _ => same_refl _
  | j :: l, before, hi => by
    have ht : ∀ (u : Seed) (k : ℕ) (hk : k < l.length), (l[k]).val = (before ++ [u]).length + k := by
      intro u k hk
      have e := hi (k+1) (by simp; omega)
      change (l[k]).val = before.length + (k+1) at e
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using e
    let cont := fun (b : Bool) (u : Seed) => l.mapM (call b i own) >>= fun rest =>
      pure (commitStep (E := E) aes D i own (before ++ u :: rest))
    have hrc (b : Bool) (u : Seed) : Reads (cont b u) :=
      reads_bind (reads_calls aes D b i own l) (fun _ => reads_pure _)
    have hnext (u : Seed) : Same (cont false u) (cont true u) := by
      simpa only [cont, List.append_assoc, List.cons_append, List.nil_append] using
        local_same i own l (before ++ [u]) (ht u)
    simp only [List.mapM_cons, bind_assoc, pure_bind]
    change Same (call false i own j >>= cont false) (call true i own j >>= cont true)
    by_cases he : i = j
    · subst j
      have hb : before.length = i.val := by have h := hi 0 (by simp); exact (h.trans (Nat.add_zero _)).symm
      have hcont (u : Seed) : cont false u = cont false zeroSeed := by
        unfold cont
        exact bind_congr (fun rest => congrArg pure (step_self_val aes D i own before rest u hb))
      intro K hK s c
      simp only [call, Bool.false_eq_true, false_and, ite_false, and_self, ite_true,
        pure_bind, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, hcont, after_bind]
      exact (discard _ _ (hrc false zeroSeed _ ⟨i,i,_,
        decodeCommit_commitBytes _ _ _ _⟩ K (fun a => hK a _ ⟨i,i,_,decodeCommit_commitBytes _ _ _ _⟩))
        s c).trans (hnext zeroSeed K hK s c)
    · have heq : call true i own j = call false i own j := by simp [call, he]
      rw [heq]
      exact same_bind (same_refl _) hnext (hrc false)

private theorem sequence_same {α : Type} :
    ∀ {n : ℕ} (f g : Fin n → SetupM C α), (∀ i, Same (f i) (g i)) → (∀ i, Reads (f i)) →
      Same (OverPermutation.sequenceFin f) (OverPermutation.sequenceFin g)
  | 0, _, _, _, _ => same_refl _
  | _+1, f, g, hs, hr => by
    simp only [OverPermutation.sequenceFin]
    apply same_bind (hs 0)
    · intro _
      exact same_bind (sequence_same (fun i => f i.succ) (fun i => g i.succ)
        (fun i => hs i.succ) (fun i => hr i.succ)) (fun _ => same_refl _) (fun _ => reads_pure _)
    · intro _
      exact reads_bind (reads_sequence _ (fun i => hr i.succ)) (fun _ => reads_pure _)

private theorem initial_same (parts : C.Party → Parts C) :
    Same (initial (E := E) aes D false parts) (initial aes D true parts) := by
  unfold initial
  apply sequence_same
  · intro i
    by_cases hi : i ∈ D.1
    · rw [ite_eq_left hi, ite_eq_left hi]
      exact same_refl _
    · rw [ite_eq_right hi, ite_eq_right hi]
      have hh := local_same (E := E) aes D i (parts i) C.parties []
        (by intro k hk; simp [Committee.parties])
      simp only [List.nil_append] at hh
      exact hh
  · intro i
    by_cases hi : i ∈ D.1
    · simp only [hi, ite_true]
      exact reads_pure _
    · simp only [hi, ite_false]
      exact reads_bind (reads_calls aes D false i (parts i) _)
        (fun cs => reads_pure (commitStep (E := E) aes D i (parts i) cs))

/-- Omitting self-commitments preserves the probability of two openings in the log. -/
theorem erase_law (A : NetAdversary (StreamWorld HashSpec C) C E) (param : PublicParam)
    (coalition : C.Party → Option (Tsig.Keys C)) (s : TableState C) (c : HashSpec.QueryCache) :
    (after (experiment aes D false A param coalition)
      (fun _ s _ => pure (decide (TwoOpenings C s.log))) s c) =ᵈ
    (after (experiment aes D true A param coalition)
      (fun _ s _ => pure (decide (TwoOpenings C s.log))) s c) := by
  have h : Same (experiment aes D false A param coalition) (experiment aes D true A param coalition) := by
    unfold experiment
    intro K hK s c
    simp only [after_bind]
    apply after_congr
    intro st t u
    apply after_congr
    intro parts t' u'
    exact initial_same aes D parts _ (fun steps x hx =>
      (reads_closed aes D).tail_ok A param coalition st parts steps x hx K (fun a => hK a x hx)) t' u'
  apply h
  intro a x _ t u _
  exact (EvalDistEq.bind_const _ _).symm

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing.Commitments
