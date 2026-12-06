module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.CommitmentLog
public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.TableEncodeRun

/-!
# An unused read of a commitment

Presampling one commit cell commutes with network calls.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing.Commitments

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal
attribute [local instance] Classical.propDecidable
attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS sampleSeeds samplePairKeys

variable {C : Committee} {E : Type} (aes : Aes) (D : Coalition C)

/-- Seed generation through the echo round, including programming at the commit round. -/
def rounds (A : NetAdversary (StreamWorld HashSpec C) C E)
    (param : PublicParam) (coalition : C.Party → Option (Tsig.Keys C)) (state : A.State)
    (parts : C.Party → Parts C) : SetupM C Unit := do
  let steps ← startSteps (byteWorld (C := C) aes).roles D fun i =>
    (seedGenWith ((byteWorld (C := C) aes).emulatedHash D) i (parts i) :
      PartyM (StreamWorld HashSpec C) C E RealSpec (Tsig.Keys C))
  let (state, steps, sent) ← stepRound (byteWorld (C := C) aes).roles D A state steps
  let s ← get
  let view := fun (i j : C.Party) => if j ∈ D.1 then readReveal .seedGen
    ((byteWorld (C := C) aes).extract s .seedGen (Msg.hashesOf (sent j i)) j i) i j else parts j
  let high ← (byteWorld (C := C) aes).roles.honest (liftM ($ᵗ BitVec 256 : ProbComp _))
  modify (programKeys (byteWorld (C := C) aes) D param coalition (Tsig.lanes4 high) view)
  let _ ← executeRounds (byteWorld (C := C) aes).roles D A (setupRounds - 1) state steps
  pure ()

/-- The pre-vote seed run from the adversary's startup and freshly drawn operator parts. -/
def run (A : NetAdversary (StreamWorld HashSpec C) C E)
    (param : PublicParam) (coalition : C.Party → Option (Tsig.Keys C)) : SetupM C Unit := do
  let state ← (byteWorld (C := C) aes).roles.adversary A.start
  let parts ← (byteWorld (C := C) aes).roles.honest
    (liftComp (OverPermutation.sequenceFin fun (_ : C.Party) => (sampleParts : ProbComp (Parts C))) _)
  rounds aes D A param coalition state parts

private theorem flags_pre (A : NetAdversary (StreamWorld HashSpec C) C E) (pub : TopPublic C)
    (init : TableState C) :
    (fun z => z.1.2.2.1) <$> ((byteWorld (C := C) aes).roles.adversary A.start >>= fun state =>
      seedGenEmulationFlags aes D pub.publicKey.publicParam pub.coalition A state).run init =
    (fun z => decide (TwoOpenings C z.2.log)) <$>
      (run aes D A pub.publicKey.publicParam pub.coalition).run init := by
  simp only [run, rounds, seedGenEmulationFlags, StateT.run_bind, StateT.run_get,
    StateT.run_pure, StateT.run_modify, map_bind, map_pure, pure_bind]

/-- The two-opening flag tests the commitment log before the vote. -/
theorem flag_eq (A : DkgForger HashSpec C E) (pub : TopPublic C) (bottom) (cache : HashSpec.QueryCache) :
    Pr{let b ← (simulateQ HashSpec.romImpl ((fun fl => fl.twoOpenings) <$>
      setupFlagsRun aes D A pub bottom)).run' cache}[b = true] =
    Pr{let z ← (simulateQ HashSpec.romImpl ((run aes D (liftNet A.net) pub.publicKey.publicParam
      pub.coalition).run ⟨∅, ∅, ∅, [], []⟩)).run' cache}[TwoOpenings C z.2.log] := by
  let B := liftNet A.net
  let init : TableState C := ⟨∅, ∅, ∅, [], []⟩
  let pre := ((byteWorld (C := C) aes).roles.adversary B.start >>= fun state =>
    seedGenEmulationFlags aes D pub.publicKey.publicParam pub.coalition B state).run init
  let tail := fun w : (B.State × (C.Party → Option (Tsig.Keys C)) × Bool × Bool × Bool) ×
      TableState C =>
    (voteRound (byteWorld (C := C) aes).roles D B w.1.1 fun i =>
      (w.1.2.1 i).map fun _ => ((byteWorld (C := C) aes).emulatedHash D).voteSeed
        pub.publicKey.publicParam).run w.2
  have heq : (fun fl => fl.twoOpenings) <$> setupFlagsRun aes D A pub bottom =
      pre >>= fun w => tail w >>= fun _ => pure w.1.2.2.1 := by
    simp only [pre, tail, B, init, setupFlagsRun, forgerSetupTopFlags, StateT.run'_eq,
      StateT.run_bind, StateT.run_pure, bind_assoc, map_bind, map_pure]
    rfl
  rw [heq, prEvent_run'_discard]
  change Pr{let b ← (simulateQ HashSpec.romImpl ((fun z => z.1.2.2.1) <$> pre)).run' cache}[
    b = true] = _
  rw [flags_pre aes D B pub init]
  simp only [simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map, decide_eq_true_eq, B, init]
end ThresholdLeanXmss.Dkg.TreeGeneration.Signing.Commitments

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing.Commitments

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal
attribute [local instance] Classical.propDecidable
variable {C : Committee} {α β γ : Type}

/-- **Observation** that reads the setup state and the byte oracle cache. -/
abbrev Obs (C : Committee) (β : Type) := TableState C → HashSpec.QueryCache → ProbComp β

/-- The observation that runs the setup computation before its continuation. -/
def after (m : SetupM C α) (K : α → Obs C β) : Obs C β := fun s c =>
  (simulateQ HashSpec.romImpl (m.run s)).run c >>= fun z => K z.1.1 z.1.2 z.2

/-- A pure result passes directly to the observation. -/
theorem after_pure (a : α) (K : α → Obs C β) : after (pure a) K = K a := by
  funext s c
  simp [after]

/-- Sequencing setup computations composes their observations. -/
theorem after_bind (m : SetupM C α) (f : α → SetupM C γ) (K : γ → Obs C β) :
    after (m >>= f) K = after m (fun a => after (f a) K) := by
  funext s c
  simp [after, StateT.run_bind, bind_assoc]

/-- Pointwise equality in law of continuations gives equal observation laws. -/
theorem after_congr (m : SetupM C α) {K K' : α → Obs C β}
    (h : ∀ a s c, K a s c =ᵈ K' a s c) (s : TableState C) (c : HashSpec.QueryCache) :
    after m K s c =ᵈ after m K' s c := EvalDistEq.bind_right _ fun z => h z.1.1 z.1.2 z.2

/-- The setup state with one answer stored in its table. -/
def fill (s : TableState C) (x : HashInput) (y : HashOutput) :=
  {s with table := s.table.cacheQuery x y}

/-- A continuation has the same law after presampling the empty cell `x`. -/
def Deferred (x : HashInput) (K : Obs C β) : Prop :=
  ∀ s c, s.table x = none → K s c =ᵈ (($ᵗ HashOutput) >>= fun y => K (fill s x y) c)

/-- **Deferred commitment read**. A setup computation preserves equality in law under
presampling an empty commitment cell for each continuation with that property. -/
def Reads (m : SetupM C α) : Prop :=
  ∀ (x : HashInput), CoupleOpenCommitInput (C := C) x →
  ∀ (K : α → Obs C Bool), (∀ a, Deferred x (K a)) → Deferred x (after m K)

/-- A pure result preserves deferred commitment reads. -/
theorem reads_pure (a : α) : Reads (C := C) (pure a) := by
  intro x _ K hK
  simpa only [after_pure] using hK a

/-- Sequencing computations preserves deferred reads when both stages preserve them. -/
theorem reads_bind {m : SetupM C α} {f : α → SetupM C γ} (hm : Reads m)
    (hf : ∀ a, Reads (f a)) : Reads (m >>= f) := by
  intro x hx K hK
  rw [after_bind]
  exact hm x hx _ fun a => hf a x hx K hK

/-- Sequencing a finite family preserves deferred reads when each entry preserves them. -/
theorem reads_sequence : ∀ {n : ℕ} (f : Fin n → SetupM C α), (∀ i, Reads (f i)) →
    Reads (OverPermutation.sequenceFin f)
  | 0, _, _ => reads_pure _
  | _+1, _, h => reads_bind (h 0) fun _ =>
    reads_bind (reads_sequence _ (fun i => h i.succ)) fun _ => reads_pure _

/-- The state after optionally logging an input and its answer. -/
def record (logged : Bool) (x : HashInput) (v : HashOutput) (s : TableState C) :=
  if logged then { s with log := s.log ++ [(x,v)] } else s

private theorem record_fill (l : Bool) (x x' : HashInput) (v w : HashOutput) (s : TableState C) :
    record l x v (fill s x' w) = fill (record l x v s) x' w := by cases l <;> rfl

/-- Recording an answer preserves the setup table. -/
theorem record_table (l : Bool) (x : HashInput) (v : HashOutput) (s : TableState C) :
    (record l x v s).table = s.table := by cases l <;> rfl

private theorem fill_swap (s : TableState C) (x y : HashInput) (hx : x ≠ y) (u v : HashOutput) :
    fill (fill s y v) x u = fill (fill s x u) y v := by
  simp [fill, QueryCache.cacheQuery_comm s.table hx]

/-- A setup byte query uses its cached answer or samples and stores a fresh answer, then
records it if logging is enabled. -/
theorem after_byte (l : Bool) (y : HashInput) (hy : ∃ q : SetupQuery C, setupBytes q = y)
    (K : HashOutput → Obs C β) (s : TableState C) (c : HashSpec.QueryCache) :
    after (byteCall l (.inr y)) K s c =
      match s.table y with
      | some u => K u (record l y u s) c
      | none => ($ᵗ HashOutput) >>= fun u => K u (record l y u (fill s y u)) c := by
  cases l <;> simp [after, byteCall, hy, tableCall, StateT.run_bind, StateT.run_mk,
    simulateQ_romImpl_liftM_run, record, fill]
  all_goals cases s.table y <;> simp

private theorem deferred_byte (l : Bool) (y : HashInput) (hy : ∃ q : SetupQuery C, setupBytes q = y)
    (x : HashInput) (K : HashOutput → Obs C β) (hK : ∀ a, Deferred x (K a)) :
    Deferred x (after (byteCall l (.inr y)) K) := by
  intro s c hx
  have eft (s : TableState C) (x : HashInput) (v : HashOutput) : (fill s x v).table = s.table.cacheQuery x v := rfl
  simp only [after_byte l y hy, eft]
  by_cases hxy : y = x
  · subst y
    simp only [hx, QueryCache.cacheQuery_self]
    exact .rfl
  · simp only [QueryCache.cacheQuery_of_ne s.table _ hxy]
    cases hy' : s.table y with
    | some u =>
      simp only [record_fill]
      exact hK u (record l y u s) c (by rw [record_table]; exact hx)
    | none =>
      simp only [record_fill]
      refine (EvalDistEq.bind_right _ (fun u => hK u (fill (record l y u s) y u) c ?_)).trans ?_
      · change ((record l y u s).table.cacheQuery y u) x = none
        rw [QueryCache.cacheQuery_of_ne _ _ (Ne.symm hxy), record_table, hx]
      · refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
        simp only [fill_swap _ x y (Ne.symm hxy)]
        exact .rfl

private theorem reads_lift (m : OracleComp SetupSpec α) : Reads (C := C) (StateT.lift m) := by
  intro x _ K hK s c hx
  simp only [after, StateT.run_lift, simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure,
    pure_bind, bind_assoc]
  exact (EvalDistEq.bind_right _ fun (z : α × HashSpec.QueryCache) => hK z.1 s z.2 hx).trans (EvalDistEq.bind_bind_swap _ _ _)

private theorem reads_stream (aes : Aes) (l : Bool) (t : (unifSpec + StreamWorld HashSpec C).Domain) :
    Reads ((byteWorld (C := C) aes).streamCall l t) := by
  rcases t with n | y | y
  · exact reads_lift _
  · change Reads (byteCall l (.inr y) : SetupM C _)
    by_cases hy : ∃ q : SetupQuery C, setupBytes q = y
    · exact fun x _ K hK => deferred_byte l y hy x K hK
    · simp only [byteCall, hy, ite_false]
      exact reads_lift _
  · intro x _ K hK s c hx
    simp only [after, ForgerWorld.streamCall, StateT.run_mk, simulateQ_bind, StateT.run_bind,
      simulateQ_romImpl_liftM_run, bind_map_left, simulateQ_pure, StateT.run_pure, pure_bind,
      bind_assoc, fill]
    exact (EvalDistEq.bind_right _ fun (z : Bit × (StreamInput C →ₒ Bit).QueryCache) => hK z.1 {s with streams := z.2} c hx).trans
      (EvalDistEq.bind_bind_swap _ _ _)

/-- Interpreting stream queries through the byte oracle preserves deferred commitment reads. -/
theorem reads_simulate (aes : Aes) (l : Bool) (m : OracleComp (unifSpec + StreamWorld HashSpec C) α) :
    Reads (simulateQ ((byteWorld (C := C) aes).streamCall l) m) := by
  induction m using OracleComp.inductionOn with
  | pure a => exact reads_pure a
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query]
    exact reads_bind (reads_stream _ _ _) ih

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing.Commitments
