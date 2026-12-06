module

public import ThresholdLeanXmssDkg.Proofs.Dealer.HybridForgeryTest

/-!
# Auxiliary state during ceremonies

A delivered ceremony commutes with each map of its auxiliary state and preserves the held keys.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}

/-- The state of the ceremonies with the state of `Aux` mapped by `g`. -/
def mapAux {σ α β : Type} (g : α → β) (s : CeremonyState C σ α) : CeremonyState C σ β :=
  ⟨s.adversary, s.held, s.flag, g s.aux⟩

section Commute

variable {m : Type → Type} [Monad m] [LawfulMonad m] (Ro : Roles hs m)
  (hash : Hash C (OracleComp (unifSpec + hs))) (circuits : RowCircuits) (settings : Settings)
  (D : Coalition C) (ceremonies : ℕ)
  (program : ℕ → Tree → OracleComp (unifSpec + hs) (C.Party → PartyM hs C E RealSpec GenTree))
  (monitor : (C.Party → Option (Tsig.Keys C)) → Tree → (C.Party → Option GenTree) →
    OracleComp (unifSpec + hs) Bool)

private theorem ceremonyRequest_mapAux {α β : Type} (g : α → β) (A : NetAdversary hs C E) (tree : Tree)
    (s : CeremonyState C A.State α) :
    (fun p => (p.1, mapAux g p.2)) <$>
        (ceremonyRequest Ro hash circuits settings D ceremonies program monitor A tree).run s =
      (ceremonyRequest Ro hash circuits settings D ceremonies program monitor A tree).run
        (mapAux g s) := by
  simp only [ceremonyRequest, mapAux, StateT.run_bind, StateT.run_get, pure_bind]
  split_ifs
  · simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, map_bind, StateT.run_set,
      StateT.run_pure, map_pure]
  · simp

/-- Mapping the auxiliary state commutes with handling a delivered ceremony request. -/
theorem deliveredRequest_mapAux {α β : Type} (g : α → β) (A : NetAdversary hs C E) (tree : Tree)
    (s : CeremonyState C A.State α) :
    (fun p => (p.1, mapAux g p.2)) <$>
        (deliveredRequest Ro hash circuits settings D ceremonies program monitor A tree).run s =
      (deliveredRequest Ro hash circuits settings D ceremonies program monitor A tree).run
        (mapAux g s) := by
  unfold deliveredRequest
  simp only [StateT.run_bind, StateT.run_get, pure_bind, map_bind]
  rw [← ceremonyRequest_mapAux Ro hash circuits settings D ceremonies program monitor g A tree s,
    bind_map_left]
  refine bind_congr fun p => ?_
  by_cases hc : s.held.kept.length < ceremonies
  · simp only [mapAux, hc, ite_true, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind,
      map_bind, StateT.run_modify, StateT.run_pure, map_pure]
  · simp [mapAux, hc]

/-- Within the ceremony limit, a request records its tree and result and preserves the held
keys and auxiliary state. -/
theorem ceremonyRequest_kept {α : Type} (A : NetAdversary hs C E) (tree : Tree)
    (s : CeremonyState C A.State α) (h : s.held.kept.length < ceremonies) :
    ∀ p ∈ support ((ceremonyRequest publicRoles hash circuits settings D ceremonies program monitor
        A tree).run s),
      p.2.held = ⟨s.held.keys, (tree, p.1) :: s.held.kept⟩ ∧ p.2.aux = s.aux := by
  intro p hp
  unfold ceremonyRequest at hp
  simp [h, publicRoles] at hp
  obtain ⟨_, -, _, _, -, ⟨-, _, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ | ⟨-, _, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩⟩ := hp <;>
    simp

/-- A request beyond the ceremony limit returns no output for any operator and preserves the
state. -/
theorem ceremonyRequest_of_not_lt {α : Type} (A : NetAdversary hs C E) (tree : Tree)
    (s : CeremonyState C A.State α) (h : ¬ s.held.kept.length < ceremonies) :
    (ceremonyRequest Ro hash circuits settings D ceremonies program monitor A tree).run s =
      pure (fun _ => none, s) := by
  simp [ceremonyRequest, h]

end Commute

section Held

/-- Adding a kept entry preserves an existing held tree. Otherwise the honest operators' output
in the entry determines the held tree. -/
private theorem heldTree_cons (D : Coalition C) (param : C.Party → Option PublicParam)
    (kept : List (Tree × (C.Party → Option GenTree))) (tree tree' : Tree)
    (out : C.Party → Option GenTree) :
    heldTree D ⟨param, (tree, out) :: kept⟩ tree' =
      (heldTree D ⟨param, kept⟩ tree').or
        (if tree = tree' then (C.parties.find? fun i => i ∉ D.1 ∧ (out i).isSome).bind out
          else none) := by
  simp only [heldTree, List.reverse_cons, List.findSome?_append, List.findSome?_cons,
    List.findSome?_nil]
  by_cases e : tree = tree'
  · subst e
    cases (C.parties.find? fun i => i ∉ D.1 ∧ (out i).isSome).bind out <;> simp
  · simp [e]

/-- The tree of the honest operators of a delivered entry is the tree of the dealer. -/
private theorem find_bind_deliver (D : Coalition C) (reference : GenTree) (kept : C.Party → Option GenTree)
    (gen : GenTree) (p : C.Party → Bool) (honest : ∀ i, p i = true → i ∉ D.1)
    (h : (C.parties.find? p).bind (deliver D reference kept) = some gen) : gen = reference := by
  rcases hf : C.parties.find? p with _ | i
  · rw [hf] at h
    cases h
  · have hi := honest i (List.find?_some hf)
    rw [hf, Option.bind_some] at h
    simp only [deliver, hi, ite_false] at h
    obtain ⟨_, -, ha⟩ := Option.map_eq_some_iff.1 h
    exact ha.symm

end Held

section Keep

variable {E : Type} (aes : Aes) (D : Coalition C) (circuits : RowCircuits) (settings : Settings)
  (ceremonies : ℕ)
  (program : ℕ → Tree → OracleComp (unifSpec + StreamWorld HashSpec C)
    (C.Party → PartyM (StreamWorld HashSpec C) C E RealSpec GenTree))
  (monitor : (C.Party → Option (Tsig.Keys C)) → Tree → (C.Party → Option GenTree) →
    OracleComp (unifSpec + StreamWorld HashSpec C) Bool)

private theorem mem_support_of_run' {α : Type} {oa : OracleComp (unifSpec + StreamWorld HashSpec C) α}
    {w : World HashSpec C} {q : α × World HashSpec C}
    (hq : q ∈ support ((simulateQ worldImpl oa).run w)) : q.1 ∈ support oa :=
  support_simulateQ_run'_subset worldImpl oa w (by rw [StateT.run'_eq, support_map]; exact ⟨q, hq, rfl⟩)

/-- A delivered ceremony preserves the held keys, auxiliary state and existing held trees. Each
tree it adds is a settled dealer tree on the held seeds. -/
theorem deliveredRequest_keep {α : Type} (A : NetAdversary (StreamWorld HashSpec C) C E)
    (tree : Tree) (s : CeremonyState C A.State α) (w : World HashSpec C)
    (p : ((C.Party → Option GenTree) × CeremonyState C A.State α) × World HashSpec C)
    (hp : p ∈ support ((simulateQ worldImpl ((deliveredRequest publicRoles
      (hiddenHash (romHash C aes) D) circuits settings D ceremonies program monitor A tree).run
        s)).run w)) :
    w ≤ p.2 ∧ p.1.2.held.keys = s.held.keys ∧ p.1.2.aux = s.aux ∧
      (∀ tree' gen, heldTree D s.held.public tree' = some gen →
        heldTree D p.1.2.held.public tree' = some gen) ∧
      (∀ tree' gen, heldTree D p.1.2.held.public tree' = some gen →
        heldTree D s.held.public tree' = some gen ∨
          (tree' = tree ∧ Settled p.2 (dealerTree (hiddenHash (romHash C aes) D).toHash
            (gameParam D s.held.keys) (gameSeeds D s.held.keys) tree) gen)) := by
  have le := run_support_le _ w p hp
  unfold deliveredRequest at hp
  simp only [StateT.run_bind, StateT.run_get, pure_bind, simulateQ_bind] at hp
  obtain ⟨q, hq, hp⟩ := (mem_support_bind_iff _ _ _).1 hp
  by_cases h : s.held.kept.length < ceremonies
  · obtain ⟨hheld, haux⟩ := ceremonyRequest_kept circuits settings D ceremonies program monitor
      (hash := hiddenHash (romHash C aes) D) A tree s h q.1 (mem_support_of_run' hq)
    simp only [h, ite_true, StateT.run_bind, StateT.run_lift, publicRoles, StateT.run_modify,
      StateT.run_pure, bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure, StateT.run_bind] at hp
    obtain ⟨r, hr, hp⟩ := (mem_support_bind_iff _ _ _).1 hp
    simp only [support_pure, Set.mem_singleton_iff] at hp
    subst hp
    have hset := dealerTree_settled_of_run aes D _ _ tree q.2 r hr
    have hkept : ∀ tree' gen, heldTree D s.held.public tree' = some gen →
        heldTree D ⟨s.held.public.publicParam, (tree, deliver D r.1 q.1.1) :: s.held.kept⟩ tree' =
          some gen := fun tree' gen hg => by
      have hg' : heldTree D ⟨s.held.public.publicParam, s.held.kept⟩ tree' = some gen := hg
      rw [heldTree_cons, hg', Option.some_or]
    refine ⟨le, by simp [hheld], by simp [haux], ?_, ?_⟩
    · intro tree' gen hg
      have := hkept tree' gen hg
      simpa [Held.public, hheld] using this
    · intro tree' gen hg
      have hg' : heldTree D ⟨s.held.public.publicParam, (tree, deliver D r.1 q.1.1) :: s.held.kept⟩
          tree' = some gen := by simpa [Held.public, hheld] using hg
      rw [heldTree_cons] at hg'
      rcases ho : heldTree D ⟨s.held.public.publicParam, s.held.kept⟩ tree' with _ | old
      · rw [ho, Option.none_or] at hg'
        split_ifs at hg' with e
        · right
          refine ⟨e.symm, ?_⟩
          rw [find_bind_deliver D r.1 q.1.1 gen _ (fun i hi => by simp at hi; exact hi.1) hg']
          exact hset
      · rw [ho, Option.some_or] at hg'
        left
        rw [← hg']
        exact ho
  · rw [ceremonyRequest_of_not_lt (hash := hiddenHash (romHash C aes) D) publicRoles circuits
      settings D ceremonies program monitor A tree s h] at hq
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hq
    subst hq
    simp only [h, ite_false, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hp
    subst hp
    exact ⟨le, rfl, rfl, fun _ _ hg => hg, fun _ _ hg => Or.inl hg⟩

end Keep

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing
