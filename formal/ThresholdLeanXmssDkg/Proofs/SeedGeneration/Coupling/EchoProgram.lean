module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.ProgrammedWrites
public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.OpeningTrace

/-!
# Reading the dealer's cells after programming

Each designated cell contains the specified value if its input was empty and the programmed
writes agree there.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing.Echo

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable
attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS sampleSeeds samplePairKeys

variable {C : Committee}

private def insertCell (s : TableState C) (p : HashInput × Seed) : TableState C :=
  if (s.table p.1).isSome then s else
    {s with table := s.table.cacheQuery p.1 (outputOfSeed p.2)}

private theorem fold_filterMap {α β σ : Type} (f : α → Option β) (g : σ → β → σ) :
    ∀ (l : List α) (s : σ), (l.filterMap f).foldl g s =
      l.foldl (fun s a => (f a).elim s (g s)) s
  | [], _ => rfl
  | a :: l, s => by cases e : f a <;> simp [e, fold_filterMap f g l]

private theorem program_fold (aes : Aes) (D : Coalition C) (publicParam : PublicParam)
    (corrupt : C.Party → Option (Tsig.Keys C)) (high : Seed) (view : C.Party → C.Party → Parts C)
    (s : TableState C) :
    (programCells D publicParam corrupt high view).foldl insertCell s =
      programKeys (byteWorld (C := C) aes) D publicParam corrupt high view s := by
  rw [coupleProgrammed_programKeys_eq]
  unfold programCells
  simp only [List.foldl_cons, List.foldl_append, List.foldl_flatMap, fold_filterMap]
  congr 1
  · funext st j
    congr 1
    funext t i
    unfold coupleProgrammedPairStep
    split_ifs <;> rfl
  · congr 1
    funext st T
    unfold coupleProgrammedTermStep
    cases C.parties.find? (fun j => decide (j ∈ D.1 ∧ j ∈ C.holders T)) <;> rfl

private theorem insert_keeps (s : TableState C) (p : HashInput × Seed) {x : HashInput} {v : HashOutput}
    (h : s.table x = some v) : (insertCell s p).table x = some v := by
  unfold insertCell
  split_ifs with hp
  · exact h
  · have hn : x ≠ p.1 := by rintro rfl; simp [h] at hp
    simpa [hn] using h

private theorem fold_keeps (xs : List (HashInput × Seed)) (s : TableState C)
    {x : HashInput} {v : HashOutput} (h : s.table x = some v) :
    (xs.foldl insertCell s).table x = some v := by
  induction xs generalizing s with
  | nil => exact h
  | cons p ps ih => exact ih _ (insert_keeps s p h)

private theorem fold_reads (xs : List (HashInput × Seed)) (s : TableState C)
    (hstart : ∀ p ∈ xs, s.table p.1 = none ∨ s.table p.1 = some (outputOfSeed p.2))
    (hagree : ¬ CellsCollide xs) (p : HashInput × Seed) (hp : p ∈ xs) :
    (xs.foldl insertCell s).table p.1 = some (outputOfSeed p.2) := by
  induction xs generalizing s with
  | nil => cases hp
  | cons a l ih =>
    have ha : (insertCell s a).table a.1 = some (outputOfSeed a.2) := by
      rcases hstart a List.mem_cons_self with he | he <;> simp [insertCell, he]
    rcases List.mem_cons.1 hp with rfl | hmem
    · exact fold_keeps l _ ha
    · apply ih _ _ (fun ⟨b, hb, c, hc, he⟩ =>
        hagree ⟨b, List.mem_cons_of_mem _ hb, c, List.mem_cons_of_mem _ hc, he⟩) hmem
      intro b hb
      by_cases eq : b.1 = a.1
      · have hv : b.2 = a.2 := by
          by_contra h
          exact hagree ⟨b, List.mem_cons_of_mem _ hb, a, List.mem_cons_self, eq, h⟩
        exact .inr (eq ▸ hv ▸ ha)
      · unfold insertCell
        split_ifs <;> simpa [eq] using hstart b (List.mem_cons_of_mem _ hb)

private theorem fold_other (xs : List (HashInput × Seed)) (s : TableState C) (x : HashInput)
    (h : ∀ p ∈ xs, x ≠ p.1) : (xs.foldl insertCell s).table x = s.table x := by
  induction xs generalizing s with
  | nil => rfl
  | cons p ps ih =>
    rw [List.foldl_cons, ih _ (fun q hq => h q (List.mem_cons_of_mem _ hq))]
    unfold insertCell
    split_ifs
    · rfl
    · exact QueryCache.cacheQuery_of_ne _ _ (h p List.mem_cons_self)

/-- Programming preserves cells outside the list of writes. -/
theorem program_other (aes : Aes) (D : Coalition C) (param : PublicParam)
    (corrupt : C.Party → Option (Tsig.Keys C)) (high : Seed) (v : C.Party → C.Party → Parts C)
    (s : TableState C) (x : HashInput)
    (h : ∀ p ∈ programCells D param corrupt high v, x ≠ p.1) :
    (programKeys (byteWorld (C := C) aes) D param corrupt high v s).table x = s.table x := by
  rw [← program_fold]
  exact fold_other _ s x h

/-- If the programmed inputs were empty and no writes conflict, each programmed cell contains
its designated seed. -/
theorem programmed (aes : Aes) (D : Coalition C) (param : PublicParam)
    (corrupt : C.Party → Option (Tsig.Keys C)) (high : Seed) (view : C.Party → C.Party → Parts C)
    (s : TableState C) (hearly : ¬ EarlyCell s (programCells D param corrupt high view))
    (hunique : ¬ CellsCollide (programCells D param corrupt high view))
    {p : HashInput × Seed} (hp : p ∈ programCells D param corrupt high view) :
    (programKeys (byteWorld (C := C) aes) D param corrupt high view s).table p.1 =
      some (outputOfSeed p.2) := by
  rw [← program_fold]
  exact fold_reads _ s (fun a ha => .inl (Option.not_isSome_iff_eq_none.1
    fun h => hearly ⟨a, ha, h⟩)) hunique p hp

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing.Echo
