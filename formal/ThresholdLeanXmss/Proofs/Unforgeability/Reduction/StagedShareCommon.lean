module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedRunCommon
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedCouplingStateTargets
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.ReplayFailedRun
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.SeedLaneCouplingSigner

/-!
# One share of the staged hop and the staged key

`innerRunSim` gives `Inner` and the invariant of the pending-query induction after a whole run of
the simulator. `share_coupled` couples one share of the two sides with `SimulatorContract`.
`keygen_publicParam` says that `P` of the staged public key is `P` of the key (`keyGen_fields`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.StagedCoupling.ShareCommon

open OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open EthLib.Cryptography.Hash.Keccak (Lanes4)
open LeanXmssStaged (PublicKeyA StateA IdealKey)
open ThresholdLeanXmss.Tprf ThresholdLeanXmss.Reduction.StagedRun
open ThresholdLeanXmss.Reduction.StagedCoupling.RunCommon
open ThresholdLeanXmss.Reduction.ExposureProof (withBit dropBit runFrom_erases dropBit_withBit)
open ThresholdLeanXmss.Reduction.ReplayKey (KeyReplay)
open Tsig (Point)

variable {C : Committee}

-- A hypothesis `z ∈ support prog` used as a term makes Lean unfold the whole program otherwise.
attribute [local irreducible] MonadAttach.support

/-! ## The facts of the staged side over a run of the simulator -/

/-- A plain run from a world is the image of a marked run from the world with the bit `false`. -/
theorem marked_of_runW {α : Type} {marked : MarkedM C α} {plain : RM C α} (he : Erases marked plain)
    (w : StagedRun.World C) (z : α × StagedRun.World C) (hz : z ∈ support (runW plain w)) :
    ∃ y ∈ support (runFrom marked (withBit false w)), y.1 = z.1 ∧ withBit y.2.usedReadDefault z.2 = y.2 := by
  have h := runFrom_erases he (withBit false w)
  rw [dropBit_withBit] at h
  rw [← h, support_map] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  exact ⟨y, hy, rfl, rfl⟩

/-- With a read content at the end, `Inner` holds after each run of a computation that keeps the
replay invariant, the key family and `FindsAll`. -/
theorem inner_of_keeps {answers : Answers} {pk : PublicKeyA} {pending pending' : Pending C} {next next' : Log C}
    {α : Type} {m : RM C α}
    (hkeeps : ∀ initial, Triple (fun w => KeyReplay pk initial w ∧ ReplayFailed.FindsAll w) m
      fun _ w => KeyReplay pk initial w ∧ ReplayFailed.FindsAll w)
    {w : StagedRun.World C} (hin : Inner answers pk pending next w) (z : α × StagedRun.World C)
    (hz : z ∈ support (runW m w)) (hagrees : z.2.cache.AgreesWithFn answers)
    (hread : ReadInvariant pending' next' (withBit false z.2)) : Inner answers pk pending' next' z.2 := by
  obtain ⟨initial, hkeygen, hfamily⟩ := hin.family
  obtain ⟨⟨⟨hlog, hrep⟩, hfamily'⟩, hfinds⟩ :=
    hkeeps initial w ⟨⟨⟨hin.logInv, hin.replay⟩, hfamily⟩, hin.findAll⟩ z hz
  have hkey : z.2.signer.key = w.signer.key := hfamily'.1.trans hfamily.1.symm
  exact ⟨hagrees, hlog, hrep, hfinds, ⟨initial, hkey ▸ hkeygen, hfamily'⟩, hread⟩

/-- The step of the facts of the staged side over a whole run of the simulator under the log in
force, for each query in work. The run under the answers moves to the random oracle
(`rightRun_support`), then to the marked run (`runFrom_erases`). The staged invariants and the
saved searches (`findsObligations`) give the facts of `Inner`. -/
theorem innerRunSim {answers : Answers} {pk : PublicKeyA} {pending : Pending C} {next : Log C} {α : Type}
    (step : StateT (SimulatorState C) (OracleComp SimulatorSpec) α) (w : StagedRun.World C)
    (hin : Inner answers pk pending next w) (hinv : (hopInduction C).Inv pk pending next (withBit false w)) :
    ∀ z ∈ support (rightRun answers (runSim next step) w),
      Inner answers pk pending next z.2 ∧ (hopInduction C).Inv pk pending next (withBit false z.2) := by
  intro z hz
  obtain ⟨hrom, hagrees⟩ := rightRun_support _ w hin.agrees z hz
  obtain ⟨y, hy, -, hyz⟩ := marked_of_runW (erases_runSim next step) w z hrom
  obtain ⟨hbit, hpost⟩ := ExposureProof.innerCuts.runSim pk pending next step (withBit false w) hinv rfl y hy
  rw [hbit] at hyz
  rw [← hyz] at hpost
  exact ⟨inner_of_keeps (fun initial => keeps_runSim (ReplayFailed.findsObligations pk initial) next step) hin z
    hrom hagrees ((hopInduction C).content _ _ _ _ hpost), hpost⟩

/-! ## One share -/

/-- The left share of an operator is a step of the simulator under the next log. -/
theorem leftRun_shareD (answers : Answers) (s : LeftWorld C) {i : C.Party} {J : C.Quorum} {x : Point} {ec : Message}
    {next : Log C} (hstep : s.log.step true (.eval i J x ec) = some next) :
    leftRun answers (liftM (shareD i J x ec) : MonitorM C Digest) s =
      leftSim answers next ((simulator C).eval i J x ec) s := by
  erw [leftRun_liftM, shareD, simulateQ_map, simulateQ_askB]
  have hstep' : Log.step true s.ideal.1 (.eval i J x ec) = some next := hstep
  erw [StateT.run_map]
  show _ <$> answersRun answers (_ <$> idealStepOver deferredSource s.ideal (.inr (.eval i J x ec))) s.cache = _
  simp only [idealStepOver, hstep']
  simp only [leftSim, answersRun]
  show (fun z => (z.1.1, ({ monitor := s.monitor, ideal := z.1.2, cache := z.2 } : LeftWorld C))) <$>
      (simulateQ (answersImpl answers)
        ((fun p : Option Digest × Log C × DeferredState × SimulatorState C => (p.1.getD ⟨0, 0⟩, p.2)) <$>
          ((runSimulatorOver deferredSource next ((simulator C).eval i J x ec) s.sim).run s.table >>=
            fun a : (Digest × SimulatorState C) × DeferredState =>
              pure ((some a.1.1, next, a.2, a.1.2) : Option Digest × Log C × DeferredState × SimulatorState C)))).run
                s.cache = _
  erw [bind_pure_comp, Functor.map_map, simulateQ_map, StateT.run_map, Functor.map_map]
  rfl

/-- A share of `R` is a step of the simulator under the next log. -/
theorem rightRun_evalR (answers : Answers) (w : StagedRun.World C) {i : C.Party} {J : C.Quorum} {x : Point}
    {ec : Message} {next : Log C} (hstep : w.r.log.step true (.eval i J x ec) = some next) :
    rightRun answers (evalR i J x ec) w =
      (fun z => (some z.1, z.2)) <$> rightRun answers (runSim next ((simulator C).eval i J x ec)) w := by
  simp only [evalR, rightRun_bind, rightRun_get, pure_bind]
  split <;> simp_all [rightRun_map]

/-- From `SharedAt`, one simulator state and one log, a share that the query in work can give
returns the same share on the two sides. `Inner` and the invariant of the pending-query induction
hold under the next log, where the entry `innerCuts.shareEntry` gives the invariant. -/
theorem share_coupled (hsim : SimulatorContract (hopInduction C)) {answers : Answers} {pk : PublicKeyA}
    {pending : Pending C} {s : LeftWorld C} {w : StagedRun.World C} (hshared : SharedAt answers pk s w)
    (hin : Inner answers pk pending w.r.log w) (hinv : (hopInduction C).Inv pk pending w.r.log (withBit false w))
    (hsimEq : s.sim = w.r.sim) (hlog : s.log = w.r.log) {i : C.Party} {J : C.Quorum} {x : Point} {ec : Message}
    {next : Log C} (hok : ExposureProof.ShareOk pending w.r i x ec)
    (hstep : w.r.log.step true (.eval i J x ec) = some next) :
    RelTriple (leftRun answers (liftM (shareD i J x ec) : MonitorM C Digest) s) (rightRun answers (evalR i J x ec) w)
      fun a b => some a.1 = b.1 ∧ SharedAt answers pk a.2 b.2 ∧ a.2.sim = b.2.r.sim ∧ a.2.log = next ∧
        b.2.r.log = next ∧ a.2.monitor = s.monitor ∧
        b.2.r = { w.r with sim := b.2.r.sim, log := next, openings := b.2.r.openings, signs := b.2.r.signs } ∧
        Inner answers pk pending next b.2 ∧ (hopInduction C).Inv pk pending next (withBit false b.2) := by
  rw [leftRun_shareD answers s (hlog ▸ hstep), rightRun_evalR answers w hstep]
  have hinv' : (hopInduction C).Inv pk pending next (withBit false w) :=
    ExposureProof.innerCuts.shareEntry pk pending w.r.log next (withBit false w) i J x ec hinv hok hstep
  have hin' : Inner answers pk pending next w :=
    { hin with read := (hopInduction C).content _ _ _ _ hinv' }
  refine relTriple_map_right (relTriple_post_mono
    (relTriple_and_support (hsim answers pk pending next Digest _ s w hshared hin' hinv' hsimEq)) ?_)
  rintro a b ⟨⟨hab, hsh, hsm, hlg, hr⟩, ha, hb⟩
  obtain ⟨hmon, hlogL⟩ := leftSim_support ha
  obtain ⟨hin'', hinv''⟩ := innerRunSim _ w hin' hinv' b hb
  exact ⟨congrArg some hab, hsh, hsm, hlogL, hlg, hmon, hr, hin'', hinv''⟩

/-! ## The staged key under fixed answers -/

/-- The key generation in the identity monad, field by field. -/
theorem keyGen_fields {H : Array UInt64 → Id Lanes4} {key : IdealKey} {pk : PublicKeyA} {initial : StateA}
    (hkey : LeanXmssStaged.keyGenFromIdeal H key = (pk, initial)) :
    ∃ xpk xsk, Internal.keyGenFrom H (key.prf H) ⟨0, 0, 0, 0⟩ = (xpk, xsk) ∧
      pk = ⟨xpk, HashSig.ofFnInOrder (2 ^ LAYER_HEIGHT) fun b =>
        LeanXmssStaged.chainEnds H xpk.publicParam (key.prf H) .top (UInt32.ofNat b.val),
        HashSig.ofFnInOrder UInt32.size fun e =>
        LeanXmssStaged.commitment H xpk.publicParam (UInt32.ofNat e.val) (key.seed .bottom (UInt32.ofNat e.val))⟩ ∧
      initial = ⟨key, xsk, fun _ => none⟩ := by
  unfold LeanXmssStaged.keyGenFromIdeal at hkey
  generalize hX : Internal.keyGenFrom H (key.prf H) ⟨0, 0, 0, 0⟩ = X at hkey
  obtain ⟨xpk, xsk⟩ := X
  change (pure (xpk, xsk) >>= _ : Id _) = _ at hkey
  rw [pure_bind] at hkey
  dsimp only at hkey
  generalize hE : HashSig.ofFnInOrder (2 ^ LAYER_HEIGHT) (fun b : Fin (2 ^ LAYER_HEIGHT) =>
        LeanXmssStaged.chainEnds H xpk.publicParam (key.prf H) .top (UInt32.ofNat b.val)) = E at hkey
  generalize hC : HashSig.ofFnInOrder UInt32.size (fun e : Fin UInt32.size =>
        LeanXmssStaged.commitment H xpk.publicParam (UInt32.ofNat e.val) (key.seed .bottom (UInt32.ofNat e.val))) = Cm at hkey
  change ((⟨xpk, E, Cm⟩ : PublicKeyA), (⟨key, xsk, fun _ => none⟩ : StateA)) = (pk, initial) at hkey
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hkey
  subst hE hC
  exact ⟨xpk, xsk, rfl, rfl, rfl⟩

/-- The key generation over the image of a map of monads. -/
theorem keyGenFromIdeal_map_monad {m m' : Type → Type} [Monad m] [Monad m'] [LawfulMonad m] [LawfulMonad m']
    (φ : ∀ {β : Type}, m β → m' β) (map_pure : ∀ {β : Type} (b : β), φ (pure b) = pure b)
    (map_bind : ∀ {β γ : Type} (x : m β) (f : β → m γ), φ (x >>= f) = φ x >>= fun b => φ (f b))
    (H : Array UInt64 → m Lanes4) (key : IdealKey) :
    φ (LeanXmssStaged.keyGenFromIdeal H key) = LeanXmssStaged.keyGenFromIdeal (fun x => φ (H x)) key := by
  simp only [LeanXmssStaged.keyGenFromIdeal, LeanXmssStaged.commitment, map_bind, map_pure,
    keyGenFrom_map_monad φ map_pure map_bind, LeanXmssStaged.prf_map_monad φ map_pure,
    HashSig.ofFnInOrder_map_monad φ map_pure map_bind, LeanXmssStaged.chainEnds_map_monad φ map_pure map_bind]

/-- The key generation under the answers is the key generation over the hash under the answers. -/
theorem keygenUnder_id {answers : Answers} {key : IdealKey} {pk : PublicKeyA} {initial : StateA}
    (h : KeygenUnder answers key pk initial) :
    LeanXmssStaged.keyGenFromIdeal (fun x => (evalWithAnswerFn answers (Unforgeability.H x) : Id Lanes4)) key = (pk, initial) :=
  (keyGenFromIdeal_map_monad (m' := Id) (fun {β} (x : OracleComp HashSpec β) => (evalWithAnswerFn answers x : Id β))
    (fun _ => rfl) (fun x f => evalWithAnswerFn_bind answers x f) _ key).symm.trans h

/-- `P` of the key generation is `P` of the ideal key. -/
theorem keyGenFrom_publicParam (H : Array UInt64 → Id Lanes4) (key : IdealKey) (s : Seed) :
    (Internal.keyGenFrom H (key.prf H) s).1.publicParam = key.publicParam :=
  rfl

/-- `P` of the staged public key is `P` of the key. -/
theorem keygen_publicParam {answers : Answers} {key : IdealKey} {pk : PublicKeyA} {initial : StateA}
    (h : KeygenUnder answers key pk initial) : pk.publicKey.publicParam = key.publicParam := by
  obtain ⟨xpk, xsk, hX, hpk, -⟩ := keyGen_fields (keygenUnder_id h)
  rw [hpk, ← keyGenFrom_publicParam (fun x => (evalWithAnswerFn answers (Unforgeability.H x) : Id Lanes4)) key
    ⟨0, 0, 0, 0⟩, hX]

end ThresholdLeanXmss.Reduction.StagedCoupling.ShareCommon
