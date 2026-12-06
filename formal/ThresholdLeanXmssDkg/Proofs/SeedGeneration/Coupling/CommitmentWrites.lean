module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.CommitmentProgram

/-!
# The log and commitment cells across programming

Reading the log commutes with an unused read.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing.Commitments

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal
attribute [local instance] Classical.propDecidable
variable {C : Committee} (aes : Aes) (D : Coalition C)

private theorem not_derive {x : HashInput} (hx : CoupleOpenCommitInput (C := C) x)
    (kind : KeyKind) (ps : List Seed) : deriveBytes .seedGen kind ps ≠ x := by
  obtain ⟨j,i,r,h⟩ := hx
  rintro rfl
  rw [decodeCommit_eq_none _ _ _ _ (fun v e => commitBytes_ne_deriveBytes j i v kind ps e.symm)] at h
  cases h

private theorem write_fill (s : TableState C) {x : HashInput} (hx : CoupleOpenCommitInput (C := C) x)
    (y : HashOutput) (kind : KeyKind) (ps : List Seed) (v : Seed) :
    writeTable (fill s x y) .seedGen kind ps v = fill (writeTable s .seedGen kind ps v) x y := by
  have hne := not_derive hx kind ps
  simp only [writeTable, fill, QueryCache.cacheQuery_of_ne _ _ hne]
  split_ifs
  · rfl
  · rw [QueryCache.cacheQuery_comm _ hne]

private theorem program_fill (param : PublicParam) (coalition : C.Party → Option (Tsig.Keys C)) (high : Seed)
    (view : C.Party → C.Party → Parts C) (s : TableState C) {x : HashInput}
    (hx : CoupleOpenCommitInput (C := C) x) (y : HashOutput) :
    programKeys (byteWorld aes) D param coalition high view (fill s x y) =
      fill (programKeys (byteWorld aes) D param coalition high view s) x y := by
  have hw : ∀ (s : TableState C) k ps v,
      (byteWorld aes).writeDerived (fill s x y) .seedGen k ps v =
      fill ((byteWorld aes).writeDerived s .seedGen k ps v) x y :=
    fun s k ps v => write_fill s hx y k ps v
  unfold programKeys
  dsimp only
  let F := fun s : TableState C => fill s x y
  have fold {α : Type} (l : List α) (g : TableState C → α → TableState C) (u u' : TableState C)
      (hu : u' = F u) (hg : ∀ s a, g (F s) a = F (g s a)) :
      l.foldl g u' = F (l.foldl g u) := by rw [hu]; exact List.foldl_hom F hg
  apply fold
  · apply fold
    · exact hw _ _ _ _
    · intro u T
      dsimp only [F]
      split <;> first | apply hw | rfl
  · intro u j
    apply fold _ _ _ _ rfl
    intro t i
    dsimp only [F]
    split <;> first | apply hw | rfl

/-- Programming derived keys preserves the log and every commitment cell. -/
theorem program_commit (param : PublicParam) (coalition : C.Party → Option (Tsig.Keys C))
    (high : Seed) (view : C.Party → C.Party → Parts C) (s : TableState C) :
    (programKeys (byteWorld aes) D param coalition high view s).log = s.log ∧
    ∀ x, CoupleOpenCommitInput (C := C) x →
      (programKeys (byteWorld aes) D param coalition high view s).table x = s.table x := by
  let I := fun u : TableState C => u.log = s.log ∧
    ∀ x, CoupleOpenCommitInput (C := C) x → u.table x = s.table x
  apply coupleOpen_programKeys_inv aes D I _ param coalition high view s ⟨rfl, fun _ _ => rfl⟩
  intro u kind ps val hu
  unfold writeTable
  dsimp only
  split_ifs
  · exact hu
  · exact ⟨hu.1, fun x hx => (QueryCache.cacheQuery_of_ne _ _ (Ne.symm (not_derive hx kind ps))).trans
      (hu.2 x hx)⟩

/-- Each seed operation preserves deferred commitment reads. -/
theorem reads_closed : Consistent aes D (C := C) (@Reads C) where
  pure := reads_pure
  bind := fun _ _ hm hf => reads_bind hm hf
  network := reads_simulate aes
  read := by
    intro x _ K hK s c hx
    simpa [after, readLog, fill] using hK s.log s c hx
  program := by
    intro param coalition high view x hx K hK s c he
    have hp := (program_commit aes D param coalition high view s).2 x hx
    simp only [after, StateT.run_modify, simulateQ_pure, StateT.run_pure, pure_bind,
      program_fill aes D _ _ _ _ _ hx]
    exact hK .unit _ c (hp.trans he)

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing.Commitments
