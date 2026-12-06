module

public import ThresholdLeanXmssDkg.Proofs.Mpc.CopyQueries.CopyCount
public import ThresholdLeanXmssDkg.Proofs.TreeGeneration.CeremonyGame

/-!
# Copy hash collisions across runs

Cached collisions persist as the hash cache grows. Correctness on collision-free executions can
therefore use a separate collision bound for the full game.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open EthLib.Base (listEquivByteArray)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

section Grow

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
  {C : Committee}

/-- Each call of the world keeps each cell of the hash cache. -/
private theorem worldImpl_preservesInv (cache : hs.QueryCache) :
    QueryImpl.PreservesInv (worldImpl (hs := hs) (C := C)) fun w => cache ≤ w.1 := by
  intro t w hw z hz
  rcases t with n | x | x
  · change z ∈ support ((StateT.lift (liftM (OracleSpec.query (spec := unifSpec) n)) :
      StateT (World hs C) ProbComp _).run w) at hz
    rw [StateT.run_lift, support_bind] at hz
    simp only [support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact hw
  · have e : (worldImpl (C := C) (.inr (.inl x))).run w =
        (fun r => (r.1, (r.2, w.2))) <$> (hs.randomOracle x).run w.1 := rfl
    rw [e, support_map] at hz
    obtain ⟨r, hr, rfl⟩ := hz
    exact hw.trans (QueryImpl.withCaching_cache_le _ x w.1 r hr)
  · have e : (worldImpl (hs := hs) (.inr (.inr x))).run w =
        (fun r => (r.1, (w.1, r.2))) <$> ((StreamInput C →ₒ Bit).randomOracle x).run w.2 := rfl
    rw [e, support_map] at hz
    obtain ⟨r, _, rfl⟩ := hz
    exact hw

/-- A computation of the world ends with a hash cache that contains the start cache. -/
theorem cache_le_of_mem_support {α : Type} (oa : OracleComp (unifSpec + StreamWorld hs C) α)
    (w : World hs C) (z : α × World hs C) (hz : z ∈ support ((simulateQ worldImpl oa).run w)) :
    w.1 ≤ z.2.1 :=
  simulateQ_run_preservesInv worldImpl (fun w' => w.1 ≤ w'.1) (worldImpl_preservesInv w.1) oa w
    le_rfl z hz

end Grow

section Rom

variable {C : Committee} {E P : Type}

/-- A collision of the copy hash stays in each world with a larger hash cache. -/
theorem noCopyCollision_of_le (aes : Aes) {w w' : World HashSpec C} (hle : w.1 ≤ w'.1)
    (h : NoCopyCollision (romHash C aes) w') : NoCopyCollision (romHash C aes) w := by
  intro x y d hlen hx hy
  obtain ⟨vx, hcx, rfl⟩ := settled_copy_cached aes w x d hx
  obtain ⟨vy, hcy, ey⟩ := settled_copy_cached aes w y _ hy
  refine h x y _ hlen (settled_copy_of_cached aes w' x vx (hle hcx)) ?_
  rw [← ey]
  exact settled_copy_of_cached aes w' y vy (hle hcy)

/-- A table of the fixed function has no copy cell. -/
theorem baseCache_copyCell (Th : HashInput → HashOutput) (b : HashInput) (hb : CopyCell b) :
    TreeGeneration.baseCache Th b = none := by
  have hnot : ¬ TreeGeneration.BaseMpcInput b := by
    rintro ((⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩) | ⟨_, _, _, rfl⟩) <;>
      exact lanesBytes_not_copyCell _ hb
  simp [TreeGeneration.baseCache, hnot]

variable [Field E] [Algebra Bit E] (K : Constants C E) (mode : ReshareMode)

/-- **The correctness of one run with no copy term.** From a cut with the correctness invariant,
the real run of the program of a proper run ends with no collision of the copy hash and without
the correctness invariant with probability at most the emulation error and the errors of the
steps. The collision is charged one time, at the end of the game. -/
theorem Run.correct_le_noCollision [Fintype E] (aes : Aes)
    (check : CheckContract (romHash C aes) K mode P)
    (Bounded : NetAdversary (StreamWorld HashSpec C) C E → Prop) (err : Sym → Instr P → ℝ≥0∞)
    (R : Run C P) (proper : R.Proper) (net : NetAdversary (StreamWorld HashSpec C) C E)
    (hnet : ∃ net₀ : NetAdversary HashSpec C E, net = liftNet net₀) (bounded : Bounded net)
    (c : Cut C P (World HashSpec C) net.State) (inv : R.CorrectInv (romHash C aes) net.State [] c)
    (fuel : ℕ) (hfuel : R.program.rounds mode Sym.start ≤ fuel) :
    Pr{let c' ← phase worldRoles R.D net fuel
        (R.program.run (hiddenHash (romHash C aes) R.D) K mode) c}[
        ¬ R.CorrectInv (romHash C aes) net.State R.program c' ∧
          NoCopyCollision (romHash C aes) c'.2] ≤
      Program.emulationError E R.program + Program.sumFrom err Sym.start R.program := by
  have keeps := Run.correct (romHash C aes) K mode (romHash_streamsSettle aes) (romHash_lanes aes)
    (romHash_copies aes) check Bounded err R proper (by simp [Run.invariant]) rfl net
    ⟨hnet, bounded⟩ c ⟨inv.1, fun _ => inv.2⟩ fuel hfuel
  refine le_trans (prEvent_mono _ _
    (fun c' => ¬ R.CorrectUpTo (romHash C aes) net.State R.program c')
    fun c' h h' => h.1 ⟨h'.1, h'.2 h.2⟩) ?_
  exact keeps

end Rom

end ThresholdLeanXmss.Mpc
