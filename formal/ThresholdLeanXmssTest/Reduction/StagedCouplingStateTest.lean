module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedCouplingStateLift

/-!
# The controls of the relation of the staged hop

The negative controls derive equal pad lanes from `OnePad` and exhibit a cache update that breaks
`EqualDomains`. `StartEqualDomains` states the start contract with equal domains.
The positive controls check the relation `Rel` on an own hash call, on a saved failed `find` and on
another left record.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.StagedCoupling

open OracleComp OracleSpec DeterministicSigning
open OracleComp.ProgramLogic.Relational
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open LeanXmssStaged (PublicKeyA)
open ThresholdLeanXmss.Tprf
open Tsig (BottomTree)

variable {C : Committee}

/-! ## One pad at both positions -/

/-- The field `Shared.pads` with one pad for position 1 and position 2 of a row. -/
def OnePad (s : LeftWorld C) (w : StagedRun.World C) : Prop :=
  ∀ b (tree : BottomTree) seed, w.r.trees b = some (some (tree, seed)) → ∃ slice, s.table.rows b = some slice ∧
    ∀ k i, (tree.cpk[k][i]).1 = Tsig.lanes2 (slice (k, i, false)) ∧ (tree.cpk[k][i]).2.1 = Tsig.lanes2 (slice (k, i, false))

/-- The rows that `treeR` saves, from its pads and from the chain ends of the staged signer. -/
def savedRows (pads : PadSlice) (ends : Vector (Vector Digest V) (2 ^ LAYER_HEIGHT)) :
    Vector (Vector (Digest × Digest × Digest) V) (2 ^ LAYER_HEIGHT) :=
  Vector.ofFn fun k => Vector.ofFn fun i => (Tsig.lanes2 (pads (k, i, false)), Tsig.lanes2 (pads (k, i, true)), ends[k][i])

theorem savedRows_entry (pads : PadSlice) (ends : Vector (Vector Digest V) (2 ^ LAYER_HEIGHT))
    (k : Fin (2 ^ LAYER_HEIGHT)) (i : Fin V) :
    ((savedRows pads ends)[k][i]).1 = Tsig.lanes2 (pads (k, i, false)) ∧
      ((savedRows pads ends)[k][i]).2.1 = Tsig.lanes2 (pads (k, i, true)) := by
  simp [savedRows]

/-- With `OnePad`, after `treeR` saved the rows of the pads, the two pads of each row have the same
lanes. -/
theorem onePad_fails {s : LeftWorld C} {w : StagedRun.World C} (h : OnePad s w) {b : Fin (2 ^ LAYER_HEIGHT)}
    {tree : BottomTree} {seed : Digest} {pads : PadSlice} {ends : Vector (Vector Digest V) (2 ^ LAYER_HEIGHT)}
    (hsaved : w.r.trees b = some (some (tree, seed))) (hrows : tree.cpk = savedRows pads ends)
    (k : Fin (2 ^ LAYER_HEIGHT)) (i : Fin V) :
    Tsig.lanes2 (pads (k, i, false)) = Tsig.lanes2 (pads (k, i, true)) := by
  obtain ⟨slice, -, hslice⟩ := h b tree seed hsaved
  obtain ⟨h₁, h₂⟩ := hslice k i
  simp only [hrows] at h₁ h₂
  rw [(savedRows_entry pads ends k i).1] at h₁
  rw [(savedRows_entry pads ends k i).2] at h₂
  exact h₁.trans h₂.symm

/-! ## Equal cache domains -/

/-- The two sides asked the same hash inputs. -/
def EqualDomains (s : LeftWorld C) (w : StagedRun.World C) : Prop :=
  ∀ input, (s.cache input).isSome = (w.cache input).isSome

/-- One hash call of one side at a new input breaks equal domains. -/
theorem equalDomains_fails {s : LeftWorld C} {w w' : StagedRun.World C} {input : HashInput} {output : HashOutput}
    (hs : s.cache input = none) (hw : w'.cache = w.cache.cacheQuery input output) : ¬EqualDomains s w' := by
  intro h
  have := h input
  rw [hs, hw, QueryCache.cacheQuery_self] at this
  cases this

/-- The start contract with equal cache domains. The left start asks the inputs of the top tree.
The right start, the staged key generation, also asks the commitment input of each of the `2^32`
leaf indices. -/
def StartEqualDomains (d : PendingInduction C) : Prop :=
  ∀ answers : Answers, RelTriple (leftStart (C := C) answers) (rightStart answers) fun a b =>
    Rel d answers b.1 a b.2 ∧ EqualDomains a b.2

/-! ## The own hash call at an input in one record -/

/-- An untagged hash call of the adversary with a left hit and a right miss gives one answer on
the two sides. The left record stays, and the right record gets the answer. -/
theorem ownByte_hit_miss (answers : Answers) {x : HashInput} (hx : ¬Tagged x) (s : LeftWorld C) (w : StagedRun.World C)
    (hs : s.cache.AgreesWithFn answers) (hw : w.cache.AgreesWithFn answers)
    (hhit : s.cache x = some (Id.run (answers x))) (hmiss : w.cache x = none) :
    leftRun answers (ownMonitored (C := C) (.inr x)) s = pure (Id.run (answers x), s) ∧
      rightRun answers (ownR (C := C) (.inr x)) w =
        pure (Id.run (answers x), { w with cache := w.cache.cacheQuery x (Id.run (answers x)) }) ∧
      (w.cache.cacheQuery x (Id.run (answers x))).AgreesWithFn answers := by
  obtain ⟨left, hleft, -, -, hleftHit⟩ := leftRun_ownByte answers hx s hs
  obtain ⟨right, hright, hrightAgrees, hrightMiss, -⟩ := rightRun_ownByte answers hx w hw
  rw [hleftHit (by simp [hhit])] at hleft
  rw [hrightMiss hmiss] at hright hrightAgrees
  exact ⟨hleft, hright, hrightAgrees⟩

/-- An untagged hash call of the adversary with a left miss and a right hit gives one answer on
the two sides. -/
theorem ownByte_miss_hit (answers : Answers) {x : HashInput} (hx : ¬Tagged x) (s : LeftWorld C) (w : StagedRun.World C)
    (hs : s.cache.AgreesWithFn answers) (hw : w.cache.AgreesWithFn answers)
    (hmiss : s.cache x = none) (hhit : w.cache x = some (Id.run (answers x))) :
    leftRun answers (ownMonitored (C := C) (.inr x)) s =
        pure (Id.run (answers x), { s with cache := s.cache.cacheQuery x (Id.run (answers x)) }) ∧
      rightRun answers (ownR (C := C) (.inr x)) w = pure (Id.run (answers x), w) ∧
      (s.cache.cacheQuery x (Id.run (answers x))).AgreesWithFn answers := by
  obtain ⟨left, hleft, hleftAgrees, hleftMiss, -⟩ := leftRun_ownByte answers hx s hs
  obtain ⟨right, hright, -, -, hrightHit⟩ := rightRun_ownByte answers hx w hw
  rw [hleftMiss hmiss] at hleft hleftAgrees
  rw [hrightHit (by simp [hhit])] at hright
  exact ⟨hleft, hright, hleftAgrees⟩

/-! ## The saved failed `find` -/

/-- A saved `find` has the two bindings and an executed search, also a failed one. -/
theorem failedFind_bound {answers : Answers} {pk : PublicKeyA} {pending : Pending C} {next : Log C}
    {w : StagedRun.World C} (h : Inner answers pk pending next w) {e : LeafIndex} (hfind : w.r.finds e = some none) :
    ∃ m, w.r.bound e = some m ∧ w.signer.bound e = some m ∧
      Resolves w.cache (LeanXmssStaged.search Unforgeability.H w.signer e m) none :=
  h.findAll.finds e none hfind

/-- The relation has no saved failed `find` at an unbound leaf index. -/
theorem failedFind_unbound {answers : Answers} {pk : PublicKeyA} {pending : Pending C} {next : Log C}
    {w : StagedRun.World C} (h : Inner answers pk pending next w) {e : LeafIndex} (hbound : w.r.bound e = none) :
    w.r.finds e ≠ some none := by
  intro hfind
  obtain ⟨m, hm, -⟩ := failedFind_bound h hfind
  rw [hbound] at hm
  cases hm

/-- A saved failed `find` at the bound message is a search with no codeword under each answer
function that agrees with the record. -/
theorem cachedFailure_eval {w : StagedRun.World C} {answers : Answers} {e : LeafIndex} {m : Message}
    (h : ReplayFailed.FindsAll w) (hagrees : w.cache.AgreesWithFn answers) (hfind : w.r.finds e = some none)
    (hbound : w.r.bound e = some m) :
    evalWithAnswerFn answers (LeanXmssStaged.search Unforgeability.H w.signer e m) = none := by
  obtain ⟨m', hm', -, hres⟩ := h.finds e none hfind
  rw [hbound, Option.some.injEq] at hm'
  subst hm'
  exact hres.eval answers fun _ _ hx => hagrees hx

/-! ## Another left record -/

/-- Another left record does not keep the relation. So a countertheorem that replaces the left
record by any record does not apply to `Rel`. -/
theorem otherCache_not_rel {d : PendingInduction C} {answers : Answers} {pk : PublicKeyA} {s : LeftWorld C}
    {w : StagedRun.World C} (input : HashInput) :
    ¬Rel d answers pk
      { s with cache := ((∅ : HashSpec.QueryCache).cacheQuery input (if Id.run (answers input) = 0 then 1 else 0)) } w := by
  intro h
  have hvalue := h.shared.2 (QueryCache.cacheQuery_self _ input _)
  change Id.run (answers input) = _ at hvalue
  split at hvalue
  · rename_i hzero
    rw [hzero] at hvalue
    exact absurd hvalue (by decide : (0 : HashOutput) ≠ 1)
  · contradiction

end ThresholdLeanXmss.Reduction.StagedCoupling
