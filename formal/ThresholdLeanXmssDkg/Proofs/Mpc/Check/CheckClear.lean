module

public import ThresholdLeanXmssDkg.Proofs.Mpc.InputRel

/-!
# The openings of the clear evaluation

Each opening of the clear evaluation is the output sharing at its `open`, and later steps only
append to the openings.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
  {C : Committee} {P : Type}

/-- An opening appends its output sharing. Other instructions append nothing. -/
private def openedPart (cs : ClearState P) : Instr P → List (List Bit × List Bit)
  | .open _ => [cs.pending]
  | _ => []

variable (hash : Tsig.Hash C (OracleComp (unifSpec + StreamWorld hs C))) (seeds : C.Term → Seed)
  (second : C.Term → Seed)

/-- A cached result of one instruction in the clear appends the openings of the instruction,
keeps the two output sharings of one length, and does not abort. -/
private theorem clear_some {w : World hs C} {cs cs' : ClearState P} {i : Instr P}
    (h : Settled w (Instr.clear hash seeds (some second) cs i) (some cs')) :
    cs'.openings = cs.openings ++ openedPart cs i ∧
      (cs.pending.1.length = cs.pending.2.length → cs'.pending.1.length = cs'.pending.2.length) ∧
      (cs.failed = false → cs'.failed = false) := by
  cases i with
  | input block select =>
    unfold Instr.clear at h
    obtain ⟨values, -, h1⟩ := h.bind_inv
    obtain ⟨others, -, h2⟩ := h1.bind_inv
    obtain rfl := Option.some.inj (Settled.unique h2 (Settled.of_pure _ _))
    exact ⟨by simp [openedPart], id, id⟩
  | «public» step =>
    unfold Instr.clear at h
    obtain ⟨r, -, h1⟩ := h.bind_inv
    have e := Settled.unique h1 (Settled.of_pure _ _)
    cases r with
    | none => cases e
    | some pub =>
      obtain rfl := Option.some.inj e.symm
      exact ⟨by simp [openedPart], id, id⟩
  | «open» store =>
    unfold Instr.clear at h
    obtain rfl := Option.some.inj (Settled.unique h (Settled.of_pure _ _))
    exact ⟨by simp [openedPart], fun _ => rfl, fun _ => rfl⟩
  | out =>
    unfold Instr.clear at h
    obtain rfl := Option.some.inj (Settled.unique h (Settled.of_pure _ _))
    exact ⟨by simp [openedPart], fun _ => by simp, id⟩
  | and =>
    unfold Instr.clear at h
    obtain rfl := Option.some.inj (Settled.unique h (Settled.of_pure _ _))
    refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> simp [openedPart]
  | rerand =>
    unfold Instr.clear at h
    obtain rfl := Option.some.inj (Settled.unique h (Settled.of_pure _ _))
    exact ⟨by simp [openedPart], id, id⟩
  | check =>
    unfold Instr.clear at h
    obtain rfl := Option.some.inj (Settled.unique h (Settled.of_pure _ _))
    exact ⟨by simp [openedPart], id, id⟩

/-- The three cases of a cached step of the clear evaluation. -/
private theorem clearStep_cases {w : World hs C} {cs cs' : ClearState P} {i : Instr P}
    (h : Settled w (Instr.clearStep hash seeds (some second) cs i) cs') :
    (cs.failed = true ∧ cs' = cs) ∨ (cs.failed = false ∧ cs' = { cs with failed := true }) ∨
      (cs.failed = false ∧ Settled w (Instr.clear hash seeds (some second) cs i) (some cs')) := by
  unfold Instr.clearStep at h
  by_cases hf : cs.failed = true
  · rw [ite_eq_left hf] at h
    exact Or.inl ⟨hf, Settled.unique h (Settled.of_pure _ _)⟩
  · rw [ite_eq_right hf] at h
    have hf' : cs.failed = false := by simpa using hf
    obtain ⟨o, ho, h2⟩ := h.bind_inv
    cases o with
    | none => exact Or.inr (Or.inl ⟨hf', Settled.unique h2 (Settled.of_pure _ _)⟩)
    | some s'' =>
      obtain rfl := Settled.unique h2 (Settled.of_pure _ _)
      exact Or.inr (Or.inr ⟨hf', ho⟩)

/-- The clear evaluation only appends to the openings. -/
theorem clearFrom_openings_prefix {w : World hs C} :
    ∀ (p : Program P) (cs₀ cs : ClearState P),
      Settled w (Program.clearFrom hash seeds (some second) p cs₀) cs → cs₀.openings <+: cs.openings
  | [], cs₀, cs, h => by
    obtain rfl := Settled.unique h (Settled.of_pure _ cs₀)
    exact List.prefix_refl _
  | i :: p, cs₀, cs, h => by
    simp only [Program.clearFrom, List.foldlM_cons] at h
    obtain ⟨cs₁, h1, h2⟩ := h.bind_inv
    have rest := clearFrom_openings_prefix p cs₁ cs h2
    refine List.IsPrefix.trans ?_ rest
    rcases clearStep_cases hash seeds second h1 with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, hc⟩
    · exact List.prefix_refl _
    · exact List.prefix_refl _
    · rw [(clear_some hash seeds second hc).1]
      exact List.prefix_append _ _

/-- With no abort, the clear evaluation keeps the two output sharings of one length, and it
appends one opening for each opened batch. -/
theorem clearFrom_openings_length {w : World hs C} :
    ∀ (p : Program P) (s₀ s : Sym) (cs₀ cs : ClearState P),
      Settled w (Program.clearFrom hash seeds (some second) p cs₀) cs → Program.symFrom s₀ p = some s →
      cs.failed = false → cs₀.pending.1.length = cs₀.pending.2.length →
      cs₀.failed = false ∧ cs.pending.1.length = cs.pending.2.length ∧
        cs.openings.length + s₀.batches = cs₀.openings.length + s.batches
  | [], s₀, s, cs₀, cs, h, hsym, ok, len => by
    obtain rfl : s₀ = s := by simpa [Program.symFrom] using hsym
    obtain rfl := Settled.unique h (Settled.of_pure _ cs₀)
    exact ⟨ok, len, rfl⟩
  | i :: p, s₀, s, cs₀, cs, h, hsym, ok, len => by
    cases hn : i.next s₀ with
    | none => simp [Program.symFrom, hn] at hsym
    | some s₁ =>
      have hsym' : Program.symFrom s₁ p = some s := by simpa [Program.symFrom, hn] using hsym
      simp only [Program.clearFrom, List.foldlM_cons] at h
      obtain ⟨cs₁, h1, h2⟩ := h.bind_inv
      rcases clearStep_cases hash seeds second h1 with ⟨hf, rfl⟩ | ⟨-, rfl⟩ | ⟨hf, hc⟩
      · have e := clearFrom_failed hash seeds (some second) p cs₁ hf
        unfold Program.clearFrom at e
        rw [e] at h2
        obtain rfl := Settled.unique h2 (Settled.of_pure _ cs₁)
        rw [hf] at ok
        cases ok
      · have e := clearFrom_failed hash seeds (some second) p { cs₀ with failed := true } rfl
        unfold Program.clearFrom at e
        rw [e] at h2
        obtain rfl := Settled.unique h2 (Settled.of_pure _ _)
        cases ok
      · obtain ⟨op, plen, pf⟩ := clear_some hash seeds second hc
        obtain ⟨-, l, n⟩ := clearFrom_openings_length p s₁ s cs₁ cs h2 hsym' ok (plen len)
        refine ⟨hf, l, ?_⟩
        rw [op, List.length_append] at n
        have b : s₁.batches = s₀.batches + (openedPart cs₀ i).length := by
          cases i <;> simp only [Instr.next] at hn <;> split_ifs at hn <;> cases hn <;>
            simp [openedPart]
        omega

end ThresholdLeanXmss.Mpc
