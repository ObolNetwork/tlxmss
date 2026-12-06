module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.EchoMiss
public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.OpeningEcho

/-!
# Echo collisions in emulated seed generation

After excluding ambiguous openings, early or conflicting writes and late hits, a discrepancy
with the dealer requires a collision between the actual shared-key inputs.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing.Echo

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable Set.monad
attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS sampleSeeds samplePairKeys

variable {C : Committee} {E : Type} (aes : Aes) (D : Coalition C)

/-- The sampled parts, network state, operator steps, messages and table state at the commit
prefix. -/
abbrev PrefixOut (A : NetAdversary (StreamWorld HashSpec C) C E) :=
  (C.Party → Parts C) × (A.State × (C.Party → Step (StreamWorld HashSpec C) C E RealSpec
    (Tsig.Keys C)) × (C.Party → C.Party → Option (Msg E))) × TableState C

/-- The prefix output paired with the state of the setup computation. -/
abbrev Before (A : NetAdversary (StreamWorld HashSpec C) C E) := PrefixOut A × TableState C

/-- The pre-vote discrepancy after excluding a late opening hit and the other flagged failures. -/
def event (dealer : Tsig.Dealer C) {σ : Type}
    (z : (σ × (C.Party → Option (Tsig.Keys C)) × Bool × Bool × Bool × Bool) ×
      HashSpec.QueryCache × (C.Party → C.Party → Option (Msg E)) × HashSpec.QueryCache) : Prop :=
  coupleOpenLate D dealer.publicParam (coalitionKeys D dealer) z.1 = true ∧
    ¬ CoupleOpenLateHit D z.2.1 z.2.2.1 z.2.2.2

/-- The seed rounds after the commit prefix. -/
def rounds (A : NetAdversary (StreamWorld HashSpec C) C E) (pre : PrefixOut A) :=
  executeRounds (byteWorld (C := C) aes).roles D A (setupRounds - 1) pre.2.1.1 pre.2.1.2.1

/-- Each receiver's view from the parts, log and messages of the commit prefix. -/
def view (A : NetAdversary (StreamWorld HashSpec C) C E) (pre : PrefixOut A) :=
  views D pre.1 pre.2.2 pre.2.1.2.2

/-- The table state after programming the dealer values from the prefix views. -/
def start (A : NetAdversary (StreamWorld HashSpec C) C E) (pre : PrefixOut A)
    (dealer : Tsig.Dealer C) (high : Seed) :=
  programKeys (byteWorld (C := C) aes) D dealer.publicParam (coalitionKeys D dealer) high
    (view D A pre) pre.2.2

private theorem rounds_hit (hn : C.n ≤ 256) (A : NetAdversary (StreamWorld HashSpec C) C E)
    (pre : PrefixOut A) (hpre : (pre, pre.2.2) ∈ support
      ((setupPrefix aes D A).run ⟨∅, ∅, ∅, [], []⟩))
    (dealer : Tsig.Dealer C) (high : Seed) (cache : HashSpec.QueryCache)
    {r} (hr : r ∈ support ((simulateQ HashSpec.romImpl
      ((rounds aes D A pre).run (start aes D A pre dealer high))).run cache))
    (hm : SetupMissesOf D dealer.publicParam (coalitionKeys D dealer) r.1.1.2)
    (htwo : ¬ TwoOpenings C r.1.2.log)
    (hearly : ¬ EarlyCell pre.2.2 (programCells D dealer.publicParam (coalitionKeys D dealer) high
      (view D A pre)))
    (hcol : ¬ CellsCollide (programCells D dealer.publicParam (coalitionKeys D dealer) high
      (view D A pre)))
    (hlate : ¬ CoupleOpenLateHit D pre.2.2.table pre.2.1.2.2 r.1.2.table) :
    Hit D (view D A pre) (tableWorld r.2 r.1.2).1 := by
  have hraw := mem_support_of_mem_support_simulateQ_run _ _ cache hr
  have hext := coupleOpen_executeRounds_extends aes D (start aes D A pre dealer high) A
    (setupRounds - 1) pre.2.1.1 pre.2.1.2.1 _ ⟨fun _ _ h => h, fun _ h => h⟩ r.1 hraw
  have hext0 := coupleOpen_programKeys_extends aes D pre.2.2 pre.2.2 ⟨fun _ _ h => h, fun _ h => h⟩
    dealer.publicParam (coalitionKeys D dealer) high (view D A pre)
  have hbefore : CoupleOpenExtends pre.2.2 r.1.2 :=
    ⟨fun x v h => hext.1 x v (hext0.1 x v h), fun e h => hext.2 e (hext0.2 e h)⟩
  refine hit_of_miss aes D _ dealer high _ (fun p hp => ?_) (fun i hi k hk => ?_) hm
  swap
  · exact compared aes D _ pre.2.2 r.1.2 (fun q => tableWorld_setup ⟨q, rfl⟩) A
      pre.2.1.1 pre.2.1.2.1 pre.1 pre.2.1.2.2 (coupleOpenRevealStage_setupPrefix aes D A _ _ hpre)
      hlate hbefore (coupleOpenCommitLogged_setupPrefix aes D hn A _ hpre)
      (fun ⟨e, he, e', he', bad⟩ => htwo ⟨e, hbefore.2 _ he, e', hbefore.2 _ he', bad⟩)
        (rounds_cached aes D A _ _ _ _ cache r hr) hi hk
  obtain ⟨kind, L, eq⟩ := programCells_isDeriveInput D _ _ _ _ p hp
  rw [tableWorld_setup (show ∃ q : SetupQuery C, setupBytes q = p.1 from
    ⟨.derive .seedGen kind L, eq.symm⟩)]
  exact hext.1 _ _ (programmed aes D _ _ _ _ _ hearly hcol hp)

/-- Given the commit prefix, the probability of an undetected discrepancy is at most the
probability of an echo collision in the subsequent rounds. -/
theorem rest_le (hn : C.n ≤ 256) (A : NetAdversary (StreamWorld HashSpec C) C E)
    (dealer : Tsig.Dealer C) {w : Before A} (hw : w ∈ support
      ((setupPrefix aes D A).run ⟨∅, ∅, ∅, [], []⟩)) (cache : HashSpec.QueryCache) (ε : ℝ≥0∞)
    (hbound : ∀ high cache', Pr{let r ← (simulateQ HashSpec.romImpl
      ((rounds aes D A w.1).run (start aes D A w.1 dealer high))).run cache'}[
        Hit D (view D A w.1) (tableWorld r.2 r.1.2).1] ≤ ε) :
    Pr{let z ← (simulateQ HashSpec.romImpl ((coupleOpenRest aes D dealer.publicParam
      (coalitionKeys D dealer) A w.1).run' w.2)).run' cache}[event (E := E) D dealer z] ≤ ε := by
  have hstate := coupleOpen_setupPrefix_state aes D A _ w hw
  obtain ⟨pre, s⟩ := w
  dsimp only at hstate hw hbound ⊢
  subst s
  rcases pre with ⟨parts, ⟨st, steps, sent⟩, s⟩
  let pre : PrefixOut A := (parts, (st, steps, sent), s)
  let V := view D A pre
  let draw := (byteWorld (C := C) aes).roles.honest
    (liftM ($ᵗ BitVec 256 : ProbComp _) : OracleComp (unifSpec + StreamWorld HashSpec C) _)
  let tail := fun (h : BitVec 256) (r : A.State × (C.Party → Option (Tsig.Keys C))) =>
    coupleOpenVoteTail aes D dealer.publicParam (coalitionKeys D dealer) A sent s V (h, r)
  have eq : (coupleOpenRest aes D dealer.publicParam (coalitionKeys D dealer) A pre).run' s =
      draw.run s >>= fun p => (rounds aes D A pre).run
        (programKeys (byteWorld aes) D dealer.publicParam (coalitionKeys D dealer) (Tsig.lanes4 p.1) V
          p.2) >>= fun r => (tail p.1 r.1).run' r.2 := by
    simp only [pre, coupleOpenRest, StateT.run'_eq, StateT.run_bind, StateT.run_modify,
      StateT.run_get, StateT.run_pure, pure_bind, map_bind, map_pure, draw, rounds, tail,
      coupleOpenVoteTail]
    rfl
  change Pr{let z ← (simulateQ HashSpec.romImpl ((coupleOpenRest aes D dealer.publicParam
    (coalitionKeys D dealer) A pre).run' s)).run' cache}[event (E := E) D dealer z] ≤ ε
  rw [eq, simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun p hp => ?_
  have hp' := mem_support_of_mem_support_simulateQ_run _ _ cache hp
  have hps : p.1.2 = s := by
    change p.1 ∈ support (((byteWorld (C := C) aes).roles.honest
      (liftComp ($ᵗ BitVec 256 : ProbComp _) _)).run s) at hp'
    rw [byteWorld_honest_liftComp] at hp'
    simp only [StateT.run_lift, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp'
    obtain ⟨_, -, he⟩ := hp'
    exact congrArg Prod.snd he
  rw [hps, simulateQ_bind, StateT.run_bind, map_bind]
  refine (prEvent_bind_le_prEvent_add_of_support _ _
    (fun r => Hit D V (tableWorld r.2 r.1.2).1) _ (ε := 0) fun r hr hnot => ?_).trans ?_
  · refine (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz he => hnot ?_).le
    have hz' := support_simulateQ_run'_subset HashSpec.romImpl ((tail p.1.1 r.1.1).run' r.1.2) r.2
      (by simpa only [StateT.run'_eq] using hz)
    simp only [tail, coupleOpenVoteTail, StateT.run'_eq, StateT.run_bind, StateT.run_get, pure_bind,
      support_map, Set.mem_image] at hz'
    obtain ⟨w, hw, rfl⟩ := hz'
    simp only [mem_support_bind_iff, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw
    obtain ⟨v, -, rfl⟩ := hw
    simp only [event, coupleOpenLate, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not] at he
    exact rounds_hit aes D hn A pre hw dealer (Tsig.lanes4 p.1.1) p.2 hr he.1.1.1.1 he.1.1.1.2
      he.1.1.2 he.1.2 he.2
  · rw [add_zero]
    exact hbound (Tsig.lanes4 p.1.1) p.2

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing.Echo
