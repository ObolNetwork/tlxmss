module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedCouplingStateTargets
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedRunCommon
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.ReplayKey
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.ProgramFacts

/-!
# The shared row read of the staged hop

`readContract` proves `ReadContract C`. At an exposed point the read of `f` on the left side and the
read of `R` on the right side give one value, under each answer function.

- An exposed point is the randomizer point of a bound leaf index or a selected chain point
  (`ReadInvariant.shares`).
- The randomizer point is the saved seed of `opening`, which is the seed of the key.
- A selected chain point is the chain value of `sign` with the saved row. Position 0 is the start of
  the key. Positions 1 and 2 are the pad of the left side plus the chain step, and the saved row has
  the same pad (`Shared.pads`).
- The left side reads no new pad, and the right side changes only the kept signatures.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.StagedCoupling.ReadProof

open OracleComp OracleSpec DeterministicSigning
open OracleComp.ProgramLogic.Relational
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput)
open LeanXmssStaged (PublicKeyA StateA IdealKey schemeA)
open ThresholdLeanXmss.Tprf ThresholdLeanXmss.Reduction.StagedRun ThresholdLeanXmss.Reduction.ReplayFacts
open ThresholdLeanXmss.Reduction.StagedCoupling.RunCommon
open Tsig (Point)

variable {C : Committee}

-- A hypothesis `z ∈ support prog` used as a term makes Lean unfold the whole program otherwise.
attribute [local irreducible] MonadAttach.support

/-! ## The values of the left side -/

/-- A step of a chain over `lanesRom` is the lift of the step over `H`. -/
theorem chainStep_lanesRom (publicParam : PublicParam) (layer : Layer) (e : UInt32) (i : Fin V)
    (mu : Fin (CHAIN_LENGTH - 1)) (value : Digest) :
    (chainStep lanesRom publicParam layer e i mu value : RomComp Digest) =
      liftM (chainStep Unforgeability.H publicParam layer e i mu value) := by
  unfold chainStep
  exact (th_map_monad (fun {β} (x : OracleComp HashSpec β) => (liftM x : RomComp β)) (fun _ => liftM_pure _)
    (fun _ _ => liftM_bind _ _) Unforgeability.H publicParam _ _).symm

/-- The chain value at position `mu` of chain `i` of bottom key `e`, from the start of the key. -/
def chainValue (key : IdealKey) (e : UInt32) (i : Fin V) (mu : Fin CHAIN_LENGTH) : OracleComp HashSpec Digest :=
  chain Unforgeability.H key.publicParam .bottom e i 0 mu.val (by have := mu.isLt; omega) (keyStart key .bottom e i)

/-- The left read at a randomizer point is the seed of the key. -/
theorem leftRun_randomizer (answers : Answers) (layer : Layer) (e : UInt32) (s : LeftWorld C) :
    leftRun answers (liftM (askB (C := C) (.value (.randomizer layer e))) : MonitorM C Digest) s =
      pure (s.table.key.seed layer e, afterRead s s.table s.cache) := by
  rw [leftRun_value]
  simp [deferredRead, rowRead, answersRun]

/-- The left read at position 0 of a chain is the start of the key. -/
theorem leftRun_zero (answers : Answers) (layer : Layer) (e : UInt32) (i : Fin V) (mu : Fin CHAIN_LENGTH)
    (hmu : mu.val = 0) (s : LeftWorld C) :
    leftRun answers (liftM (askB (C := C) (.value (.chain layer e i mu))) : MonitorM C Digest) s =
      pure (keyStart s.table.key layer e i, afterRead s s.table s.cache) := by
  rw [leftRun_value]
  cases layer <;> simp [deferredRead, rowRead, answersRun, hmu]

/-- The left read at position 1 or 2 of a bottom chain with saved pads is the pad plus the chain
value, and it samples no pad. -/
theorem leftRun_row (answers : Answers) (e : UInt32) (i : Fin V) (mu : Fin CHAIN_LENGTH)
    (hmu : 0 < mu.val ∧ mu.val ≤ 2) (s : LeftWorld C) (slice : PadSlice)
    (hslice : s.table.rows (Tsig.treeOf e) = some slice)
    (hcache : s.cache.AgreesWithFn answers) :
    ∃ next : HashSpec.QueryCache, next.AgreesWithFn answers ∧
      leftRun answers (liftM (askB (C := C) (.value (.chain .bottom e i mu))) : MonitorM C Digest) s =
        pure (Tsig.xor (Tsig.lanes2 (slice (Tsig.keyOf e, i, decide (mu.val = 2))))
          (evalWithAnswerFn answers (chainValue s.table.key e i mu)), afterRead s s.table next) := by
  obtain ⟨m, hm⟩ := mu
  simp only at hmu
  have hkey : (⟨e.toFin.val % 2 ^ LAYER_HEIGHT, Nat.mod_lt _ (by decide)⟩ : Fin (2 ^ LAYER_HEIGHT)) = Tsig.keyOf e :=
    Fin.ext rfl
  obtain rfl | rfl : m = 1 ∨ m = 2 := by omega
  · obtain ⟨next, hrun, hnext⟩ := answersRun_hash answers
      (chainStep Unforgeability.H s.table.key.publicParam .bottom e i ⟨0, by decide⟩ (keyStart s.table.key .bottom e i))
      s.cache hcache
    refine ⟨next, hnext, ?_⟩
    rw [leftRun_value]
    simp [deferredRead, rowRead, hslice, padRows, chainStep_lanesRom]
    rw [answersRun_map, hrun]
    simp only [map_pure]
    rfl
  · obtain ⟨next, hrun, hnext⟩ := answersRun_hash answers
      (chainStep Unforgeability.H s.table.key.publicParam .bottom e i ⟨0, by decide⟩
          (keyStart s.table.key .bottom e i) >>=
        chainStep Unforgeability.H s.table.key.publicParam .bottom e i ⟨1, by decide⟩) s.cache hcache
    refine ⟨next, hnext, ?_⟩
    rw [leftRun_value]
    simp [deferredRead, rowRead, hslice, padRows, chainStep_lanesRom]
    rw [← map_bind, ← liftM_bind, answersRun_map, hrun]
    simp only [map_pure]
    rfl

/-! ## The values of the right side -/

/-- Chain `i` of the starts of an ideal key is `keyStart`. -/
theorem idealStartVector_get (key : IdealKey) (layer : Layer) (e : UInt32) (i : Fin V) :
    (LeanXmssStaged.CappedChain.idealStartVector key layer e)[i] = keyStart key layer e i := by
  simp only [LeanXmssStaged.CappedChain.idealStartVector, keyStart]
  rcases Nat.mod_two_eq_zero_or_one i.val with h | h <;> simp [h, halfOf]

/-- The chain values of `sign` under the answers are the chain values from the start of the key. -/
theorem chainVector_eval (answers : Answers) (key : IdealKey) (e : LeafIndex) (d : Vector (Fin CHAIN_LENGTH) V)
    (l : Fin V) :
    (evalWithAnswerFn answers (chainVector key e d))[l] = evalWithAnswerFn answers (chainValue key e l d[l]) := by
  unfold chainVector
  rw [LeanXmssStaged.CappedChain.chainStarts_ideal, pure_bind,
    HashSig.ofFnInOrder_map_monad (fun {β} (x : OracleComp HashSpec β) => (evalWithAnswerFn answers x : Id β))
      (fun b => evalWithAnswerFn_pure answers b) (fun x f => evalWithAnswerFn_bind answers x f)]
  show (Id.run (ofFnInOrder V _))[l] = _
  rw [HashSig.ofFnInOrder_run]
  have h := idealStartVector_get key .bottom e l
  simp only [Fin.getElem_fin] at h
  simp only [chainValue, Vector.getElem_ofFn, UInt32.ofNat_toNat, Fin.getElem_fin, h]
  rfl

/-- `sign` after a successful `find` gives a signature whose chain values are those of the codeword
of `find`, fixed by the cache after it. The proof is the one of `ExposureProof.sign_succeeds`. -/
theorem sign_chains {w : StagedRun.World C} (hw : Replay w) {e : LeafIndex} {r : Randomizer}
    {d : Vector (Fin CHAIN_LENGTH) V} {x : Tsig.BottomTree × Digest} (hf : w.r.finds e = some (some (r, d)))
    (ht : w.r.trees (Tsig.treeOf e) = some (some x)) :
    ∃ m, w.r.bound e = some m ∧ ∀ y ∈ support (romRun (schemeA.sign w.signer (.sign e m)) w.cache),
      ∃ σ, y.1.1 = some (.signature σ) ∧ Resolves y.2 (chainVector w.signer.key e d) σ.bottom.chainValues := by
  obtain ⟨m, hb, hsb, hsearch⟩ := hw.finds e (r, d) hf
  refine ⟨m, hb, fun y hy => ?_⟩
  obtain ⟨t₀, hbuild, hreply⟩ := hw.trees _ _ ht
  obtain ⟨top, htop⟩ := (treeReply_answer hreply).2 ⟨_, rfl⟩
  obtain ⟨⟨answer, signer⟩, cache⟩ := y
  obtain ⟨hle, hres, -⟩ := signer_run hw.keyCache hy
  have hr : w.signer.refuses e m = false := by simp [LeanXmssStaged.StateA.refuses, hsb]
  simp only [LeanXmssStaged.answerA, hr, Bool.false_eq_true, ite_false] at hres
  obtain ⟨⟨result, sk'⟩, hsigned, hres⟩ := hres.of_bind
  obtain ⟨rfl, -⟩ := Prod.mk.inj hres.pure_inv.symm
  obtain ⟨σ, hok, -, hchains⟩ :=
    sign_of_find hw.param (keptResolve_mono hw.keyCache hle) (hsearch.mono hle) (hbuild.mono hle) htop hsigned
  exact ⟨σ, by rw [show result = .ok σ from hok]; rfl, hchains⟩

/-- `askSign` after a successful `find` gives a signature with the chain values of the codeword,
from the kept one or from a new `sign`. It changes only the kept signatures. -/
theorem askSign_chains {w : StagedRun.World C} (hw : Replay w) {e : LeafIndex} {r : Randomizer}
    {d : Vector (Fin CHAIN_LENGTH) V} {x : Tsig.BottomTree × Digest} (hf : w.r.finds e = some (some (r, d)))
    (ht : w.r.trees (Tsig.treeOf e) = some (some x)) {z : Option Signature × StagedRun.World C}
    (hz : z ∈ support (runW (askSign e : RM C _) w)) :
    ∃ σ, z.1 = some σ ∧ z.2.r = { w.r with signs := Function.update w.r.signs e (some (some σ)) } ∧
      Resolves z.2.cache (chainVector w.signer.key e d) σ.bottom.chainValues := by
  unfold askSign at hz
  obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
  rw [mem_support_runW_get] at hy
  subst hy
  rcases hs : w.r.signs e with _ | kept
  · obtain ⟨m, hb, hsucc⟩ := sign_chains hw hf ht
    simp only [hs, hb] at hz
    obtain ⟨⟨answer, w₁⟩, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    obtain ⟨signer, cache, hrun, hw₁⟩ := (mem_support_runW_requestA _ w _).1 hy
    obtain ⟨σ, hσ, hchains⟩ := hsucc _ hrun
    dsimp only at hσ hw₁ hz hchains
    subst hσ hw₁
    obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    rw [mem_support_runW_modify] at hy
    subst hy
    obtain rfl := eq_of_mem_support_runW_pure hz
    exact ⟨σ, rfl, rfl, hchains⟩
  · obtain ⟨σ, rfl, -, hchains⟩ := hw.signs e r d kept hf hs
    simp only [hs] at hz
    obtain rfl := eq_of_mem_support_runW_pure hz
    refine ⟨σ, rfl, ?_, hchains⟩
    rw [← hs, Function.update_eq_self]

/-- The read of `R` at an exposed point is the saved seed of `opening` at the randomizer point of a
bound leaf index, or the unmasked chain value of `sign` at a selected chain point. It changes only
the kept signatures. -/
theorem readF_value {pending : Pending C} {next : Log C} {w : StagedRun.World C}
    (hread : ReadInvariant pending next ⟨false, w.r, w.signer, w.log, w.cache⟩) (hw : Replay w) {x : Point}
    (hx : next.Exposed x) {z : Digest × StagedRun.World C} (hz : z ∈ support (runW (readF x) w)) :
    z.2.r = { w.r with signs := z.2.r.signs } ∧
      ((∃ e seed, x = .randomizer .bottom e ∧ w.r.openings e = some (some seed) ∧ z = (seed, w)) ∨
        ∃ e l mu d tree, ∃ σ : Signature, x = .chain .bottom e l mu ∧ d[l] = mu ∧ 0 < CHAIN_LENGTH - 1 - mu.val ∧
          (∃ r, w.r.finds e = some (some (r, d))) ∧ (∃ seed, w.r.trees (Tsig.treeOf e) = some (some (tree, seed))) ∧
          Resolves z.2.cache (chainVector w.signer.key e d) σ.bottom.chainValues ∧
          z.1 = Tsig.unmask tree.cpk[Tsig.keyOf e][l] mu σ.bottom.chainValues[l]) := by
  obtain ⟨ec, hec⟩ := hx
  obtain ⟨e, hb, hshape⟩ := hread.shares x ec (hread.queried_nonempty hec)
  rcases hshape with rfl | ⟨l, mu, rfl, ⟨r, d⟩, ⟨tree, seed⟩, hf, hmu, hlt, ht⟩
  · obtain ⟨seed, hopen⟩ := hread.opening e ec hb
    simp only [readF] at hz
    obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    obtain rfl := ExposureProof.askOpening_cached hopen hy
    obtain rfl := eq_of_mem_support_runW_pure hz
    exact ⟨rfl, .inl ⟨e, seed, rfl, hopen, rfl⟩⟩
  · simp only [readF] at hz
    obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    rw [mem_support_runW_get] at hy
    subst hy
    have hmu' : d[l] = mu := hmu
    have hf' : w.r.finds e = some (some (r, d)) := hf
    have ht' : w.r.trees (Tsig.treeOf e) = some (some (tree, seed)) := ht
    simp only [hf', ht', hmu', hlt, and_self, ite_true] at hz
    obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
    obtain ⟨σ, hσ, hst, hchains⟩ := askSign_chains hw hf' ht' hy
    rw [hσ] at hz
    obtain rfl := eq_of_mem_support_runW_pure hz
    refine ⟨by rw [hst], .inr ⟨e, l, mu, d, tree, σ, rfl, hmu', by omega, ⟨r, hf'⟩, ⟨seed, ht'⟩, hchains, rfl⟩⟩

/-! ## The shared row read -/

/-- A pure left side is coupled with each right side whose results all relate to it. -/
theorem relTriple_pure_left {α β : Type} {a : α} {ob : ProbComp β} {R : RelPost α β} (h : ∀ b ∈ support ob, R a b) :
    RelTriple (pure a : ProbComp α) ob R :=
  relTriple_post_mono (relTriple_prod (P := fun x => x = a) (Q := R a) (fun x hx => by simpa using hx) h)
    fun x b hxb => hxb.1 ▸ hxb.2

/-- `SharedAt` after a read, when the left side keeps its table and the right side keeps its key
and each field but the kept signatures. -/
theorem sharedAt_after {answers : Answers} {pk : PublicKeyA} {s : LeftWorld C} {w w' : StagedRun.World C}
    (hs : Shared pk s w) {cache : HashSpec.QueryCache} (hcache : cache.AgreesWithFn answers)
    (hr : w'.r = { w.r with signs := w'.r.signs }) (hkey : w'.signer.key = w.signer.key) :
    SharedAt answers pk (afterRead s s.table cache) w' ∧ ReadFrame s (afterRead s s.table cache) w w' := by
  have hr' : w'.r = { w.r with openings := w'.r.openings, signs := w'.r.signs } := by
    rw [hr]
  refine ⟨⟨⟨hs.key.trans hkey.symm, hs.dealer, by rw [hr]; exact hs.bound, fun b => by rw [hr]; exact hs.trees b,
    fun b tree seed h => by rw [hkey]; exact hs.topSeed b tree seed (by rw [hr] at h; exact h),
    fun b tree seed h => hs.pads b tree seed (by rw [hr] at h; exact h),
    fun b h => hs.fresh b (by rw [hr] at h; exact h),
    fun e seed h => by rw [hkey]; exact hs.openings e seed (by rw [hr] at h; exact h)⟩, hcache⟩,
    rfl, rfl, rfl, hr'⟩

/-- The shared row read, `ReadContract C`. -/
theorem readContract : ReadContract C := by
  intro answers pk pending next x s w hsa hin hx
  obtain ⟨hs, hleft⟩ := hsa
  have hread := hin.read
  obtain ⟨initial, -, hfam⟩ := hin.family
  have hright : ∀ b ∈ support (rightRun answers (readF x) w), b.2.cache.AgreesWithFn answers ∧
      b.2.signer.key = w.signer.key ∧ _ := fun b hb => by
    obtain ⟨hb', hagree⟩ := rightRun_support _ w hin.agrees b hb
    have hk := ReplayKey.keyFamily_run initial (readF x) w hfam b hb'
    exact ⟨hagree, hk.1.trans hfam.1.symm, readF_value hread hin.replay hx hb'⟩
  obtain ⟨ec, hec⟩ := hx
  obtain ⟨e, hb, hshape⟩ := hread.shares x ec (hread.queried_nonempty hec)
  rcases hshape with rfl | ⟨l, mu, rfl, ⟨r, d⟩, ⟨tree, seed⟩, hf, hmu, hlt, ht⟩
  · rw [leftRun_randomizer]
    refine relTriple_pure_left fun b hb => ?_
    obtain ⟨hagree, hkey, hr, hcase⟩ := hright b hb
    rcases hcase with ⟨e', seed', hxe, hopen, rfl⟩ | ⟨e', l', mu', d', tree', σ, hxe, -⟩
    · cases hxe
      exact ⟨by rw [hs.key, hs.openings e seed' hopen], sharedAt_after hs hleft hr hkey⟩
    · cases hxe
  · have hf' : w.r.finds e = some (some (r, d)) := hf
    have ht' : w.r.trees (Tsig.treeOf e) = some (some (tree, seed)) := ht
    have hmu' : d[l] = mu := hmu
    -- The value of the right side at this chain point.
    have hvalue : ∀ b ∈ support (rightRun answers (readF (.chain .bottom e l mu)) w),
        b.1 = Tsig.unmask tree.cpk[Tsig.keyOf e][l] mu (evalWithAnswerFn answers (chainValue w.signer.key e l mu)) := by
      intro b hb
      obtain ⟨hagree, -, -, hcase⟩ := hright b hb
      rcases hcase with ⟨e', seed', hxe, -⟩ |
        ⟨e', l', mu', d', tree', σ, hxe, hd, -, ⟨r', hf2⟩, ⟨seed', ht2⟩, hres, hval⟩
      · cases hxe
      · cases hxe
        rw [hf'] at hf2
        rw [ht'] at ht2
        cases hf2
        cases ht2
        rw [hval, ← hres.eval answers fun _ _ h => hagree h, chainVector_eval, hd]
    have hpost : ∀ (v : Digest) (cache : HashSpec.QueryCache), cache.AgreesWithFn answers →
        (∀ b ∈ support (rightRun answers (readF (.chain .bottom e l mu)) w), v = b.1) →
        ∀ b ∈ support (rightRun answers (readF (.chain .bottom e l mu)) w),
          v = b.1 ∧ SharedAt answers pk (afterRead s s.table cache) b.2 ∧
            ReadFrame s (afterRead s s.table cache) w b.2 :=
      fun v cache hcache hv b hb => by
        obtain ⟨-, hkey, hr, -⟩ := hright b hb
        exact ⟨hv b hb, sharedAt_after hs hcache hr hkey⟩
    have hlt' : mu.val < 3 := hlt
    by_cases h0 : mu.val = 0
    · rw [leftRun_zero answers .bottom e l mu h0]
      refine relTriple_pure_left (hpost _ _ hleft fun b hb => ?_)
      rw [hvalue b hb, hs.key]
      obtain ⟨m, hm⟩ := mu
      simp only at h0
      subst h0
      rfl
    · obtain ⟨slice, hslice, hrow⟩ := hs.pads _ tree seed ht'
      obtain ⟨next', hnext, hrun⟩ := leftRun_row answers e l mu (by omega) s slice hslice hleft
      rw [hrun]
      refine relTriple_pure_left (hpost _ _ hnext fun b hb => ?_)
      rw [hvalue b hb, hs.key]
      obtain ⟨m, hm⟩ := mu
      obtain rfl | rfl : m = 1 ∨ m = 2 := by simp only at h0 hlt'; omega
      · show Tsig.xor (Tsig.lanes2 (slice (Tsig.keyOf e, l, false))) _ = Tsig.xor tree.cpk[Tsig.keyOf e][l].1 _
        rw [(hrow (Tsig.keyOf e) l).1]
      · show Tsig.xor (Tsig.lanes2 (slice (Tsig.keyOf e, l, true))) _ = Tsig.xor tree.cpk[Tsig.keyOf e][l].2.1 _
        rw [(hrow (Tsig.keyOf e) l).2]

end ThresholdLeanXmss.Reduction.StagedCoupling.ReadProof
