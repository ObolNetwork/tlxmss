module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.MarkedInduction
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedInvariants

/-!
# The lift of the pending-query induction and the bridge of the two carriers

`pendingInductionLift` proves `PendingInductionLift C`. A reachable marked run is a start and then
one run of the program of the adversary from a joint state (`decomposes`). `runFrom_erases` is the
bridge to the world of the staged invariants. The last part has the run lemmas of a marked step.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.ExposureProof

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open EthLib.Cryptography.SufCma (randomOracleModel runIn)
open LeanXmssStaged (RequestA AnswerA PublicKeyA StateA schemeA)
open ThresholdLeanXmss.Tprf ThresholdLeanXmss.Reduction.StagedRun

variable {C : Committee}

/-! ## The two laws of a step -/

theorem romRun_pure {α : Type} (a : α) (cache : HashSpec.QueryCache) :
    romRun (pure a : OracleComp (unifSpec + HashSpec) α) cache = pure (a, cache) := by
  simp [romRun]

theorem romRun_bind {α β : Type} (x : OracleComp (unifSpec + HashSpec) α) (f : α → OracleComp (unifSpec + HashSpec) β)
    (cache : HashSpec.QueryCache) : romRun (x >>= f) cache = romRun x cache >>= fun p => romRun (f p.1) p.2 := by
  simp [romRun]

theorem runFrom_pure {α : Type} (a : α) (J : Joint C) : runFrom (pure a : MarkedM C α) J = pure (a, J) := by
  simp [runFrom, romRun_pure]

theorem runFrom_bind {α β : Type} (x : MarkedM C α) (f : α → MarkedM C β) (J : Joint C) :
    runFrom (x >>= f) J = runFrom x J >>= fun p => runFrom (f p.1) p.2 := by
  simp [runFrom, romRun, List.append_assoc]

/-- The induction over a program for each invariant of the joint state. -/
theorem runFrom_simulateQ_inv {ι : Type} {spec : OracleSpec ι} (impl : QueryImpl spec (MarkedM C)) (P : Joint C → Prop)
    (h : ∀ t J, P J → ∀ z ∈ support (runFrom (impl t) J), P z.2) {α : Type} (oa : OracleComp spec α) :
    ∀ J, P J → ∀ z ∈ support (runFrom (simulateQ impl oa) J), P z.2 := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro J hJ z hz
    rw [simulateQ_pure, runFrom_pure, support_pure] at hz
    cases hz
    exact hJ
  | query_bind t k ih =>
    intro J hJ z hz
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map] at hz
    rw [runFrom_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    exact ih y.1 y.2 (h t J hJ y hy) z hz

/-! ## The lift -/

/-- The run of the adversary in the staged game is a start and then steps from the joint state. -/
def Decomposes (C : Committee) : Prop :=
  ∀ (A : Tsig.Adversary HashSpec C) (tr : MarkedTrace C), MarkedReachable A tr →
    ∃ J₀, Start tr.trace.publicKey J₀ ∧
      ∃ z ∈ support (runFrom (simulateQ (ownRMarked (C := C) + operatorRMarked (C := C) tr.trace.publicKey)
        (A.main (publicOutput tr.trace.publicKey))) J₀),
        tr.usedReadDefault = z.2.usedReadDefault ∧ tr.trace.state = z.2.state

theorem lift_of_decomposes (hdec : Decomposes C) : PendingInductionLift C := by
  rintro ⟨ind⟩
  have main : ∀ (A : Tsig.Adversary HashSpec C) (tr : MarkedTrace C), MarkedReachable A tr →
      tr.usedReadDefault = false ∧ ∃ J : Joint C, J.state = tr.trace.state ∧ ReadInvariant .idle J.state.log J := by
    intro A tr htr
    obtain ⟨J₀, hstart, z, hz, hbit, hstate⟩ := hdec A tr htr
    have hJ₀ : J₀.usedReadDefault = false ∧ ind.Inv tr.trace.publicKey .idle J₀.state.log J₀ := by
      have hinv := ind.start _ _ hstart
      obtain ⟨y, _, _, rfl⟩ := hstart
      exact ⟨rfl, hinv⟩
    have h := runFrom_simulateQ_inv (ownRMarked (C := C) + operatorRMarked (C := C) tr.trace.publicKey)
      (fun J => J.usedReadDefault = false ∧ ind.Inv tr.trace.publicKey .idle J.state.log J)
      (fun t J hJ z hz => ind.query _ J t hJ.2 hJ.1 z hz) (A.main (publicOutput tr.trace.publicKey)) J₀ hJ₀ z hz
    exact ⟨hbit.trans h.1, z.2, hstate.symm, ind.content _ _ _ _ h.2⟩
  refine ⟨fun A tr htr => (main A tr htr).1, fun A trace htrace leafIndex hsign => ?_⟩
  obtain ⟨bit, hbit⟩ := (reachable_iff_marked A trace).1 htrace
  obtain ⟨_, J, hstate, hinv⟩ := main A ⟨trace, bit⟩ hbit
  have := hinv.exposure_idle leafIndex (by rw [hstate]; exact hsign)
  rwa [hstate] at this

/-- The run in the model is a run on the random oracle from the empty cache, for each instance
term. -/
theorem runIn_rom_inst {α : Type} (i₁ : DecidableEq HashSig.HashInput) (i₂ : ∀ t, SampleableType (HashSpec.Range t))
    (oa : OracleComp (unifSpec + HashSpec) α) :
    runIn (@randomOracleModel _ HashSpec i₁ i₂) oa =
      Prod.fst <$> (simulateQ (@OracleSpec.romImpl _ HashSpec i₁ i₂) oa).run ∅ := rfl

/-- The instance of equality on the inputs of the random oracle on bytes, as one term. -/
abbrev hashDecEq : DecidableEq HashSig.HashInput := inferInstance
/-- The instance of sampling on the outputs of the random oracle on bytes, as one term. -/
abbrev hashSampler : ∀ t, SampleableType (HashSpec.Range t) := inferInstance

/-- A run on the random oracle with equal instance terms is `romRun`. Two statements of one run can
have different proof terms in the sampling instance. So the membership comes first, the instance
terms come from it, and the two equations are small. -/
theorem mem_romRun {α : Type} {i₁ : DecidableEq HashSig.HashInput} {i₂ : ∀ t, SampleableType (HashSpec.Range t)}
    {oa : OracleComp (unifSpec + HashSpec) α} {cache : HashSpec.QueryCache} {z : α × HashSpec.QueryCache}
    (h : z ∈ support ((simulateQ (@OracleSpec.romImpl _ HashSpec i₁ i₂) oa).run cache))
    (h₁ : i₁ = hashDecEq) (h₂ : i₂ = hashSampler) : z ∈ support (romRun oa cache) := by
  subst h₁ h₂
  exact h

theorem mem_romRun_bind {α β : Type} (x : OracleComp (unifSpec + HashSpec) α) (f : α → OracleComp (unifSpec + HashSpec) β)
    (cache : HashSpec.QueryCache) (z : β × HashSpec.QueryCache) (hz : z ∈ support (romRun (x >>= f) cache)) :
    ∃ y ∈ support (romRun x cache), z ∈ support (romRun (f y.1) y.2) := by
  rw [romRun_bind, mem_support_bind_iff] at hz
  exact hz

/-- The run of the adversary after the start. -/
def advRun (A : Tsig.Adversary HashSpec C)
    (s : PublicKeyA × (SimulatorState C × StateA) × QueryLog (SufCma.SigningSpec RequestA AnswerA)) :
    OracleComp (unifSpec + HashSpec)
      ((((Tsig.Forgery × Bool) × RState C) × StateA) × QueryLog (SufCma.SigningSpec RequestA AnswerA)) :=
  ((simulateQ gameOracle (((simulateQ (ownRMarked (C := C) + operatorRMarked (C := C) s.1)
    (A.main (publicOutput s.1))).run false).run (RState.init s.2.1.1))).run s.2.1.2).run

/-- The end of the staged game after the run of the adversary. -/
def finish (s : PublicKeyA × (SimulatorState C × StateA) × QueryLog (SufCma.SigningSpec RequestA AnswerA))
    (y : (((Tsig.Forgery × Bool) × RState C) × StateA) × QueryLog (SufCma.SigningSpec RequestA AnswerA)) :
    OracleComp (unifSpec + HashSpec) (MarkedTrace C) := do
  let verified ← schemeA.verify s.1 (outputR (y.1.1.1.1, y.1.1.2)).message (outputR (y.1.1.1.1, y.1.1.2)).signature
  let canonical ← (liftM (Internal.signWithTrials Unforgeability.H (y.1.2.key.prf Unforgeability.H) y.1.2.secretKey
    y.1.1.1.1.signature.leafIndex y.1.1.1.1.message (hashTrials Unforgeability.H)) : OracleComp (unifSpec + HashSpec) _)
  pure ⟨⟨s.1, y.1.1.1.1, y.1.1.2, s.2.2 ++ y.2, verified, canonical.1.toOption⟩, y.1.1.1.2⟩

theorem shape (A : Tsig.Adversary HashSpec C) :
    stagedShadowMarked A = startRun C >>= fun s => advRun A s >>= fun y => finish s y := by
  unfold stagedShadowMarked runRMarked startRun advRun finish
  simp only [simulateQ_bind, StateT.run_bind, WriterT.run_bind', bind_assoc, pure_bind, bind_map_left, Prod.map_fst,
    Prod.map_snd, id_eq]

theorem finish_fields (s : PublicKeyA × (SimulatorState C × StateA) × QueryLog (SufCma.SigningSpec RequestA AnswerA))
    (y : (((Tsig.Forgery × Bool) × RState C) × StateA) × QueryLog (SufCma.SigningSpec RequestA AnswerA))
    (cache : HashSpec.QueryCache) (z : MarkedTrace C × HashSpec.QueryCache)
    (hz : z ∈ support (romRun (finish s y) cache)) :
    z.1.usedReadDefault = y.1.1.1.2 ∧ z.1.trace.state = y.1.1.2 ∧ z.1.trace.publicKey = s.1 := by
  unfold finish at hz
  obtain ⟨v, hv, hz⟩ := mem_romRun_bind _ _ _ _ hz
  obtain ⟨c, hc, hz⟩ := mem_romRun_bind _ _ _ _ hz
  rw [romRun_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  exact ⟨rfl, rfl, rfl⟩

theorem decomposes : Decomposes C := by
  intro A tr htr
  unfold MarkedReachable at htr
  rw [runIn_rom_inst, support_map, Set.mem_image] at htr
  obtain ⟨z, hz, hztr⟩ := htr
  have hz := mem_romRun hz rfl rfl
  rw [shape] at hz
  obtain ⟨s, hs, hz⟩ := mem_romRun_bind (startRun C) (fun s => advRun A s >>= fun y => finish s y) ∅ z hz
  obtain ⟨y, hy, hz⟩ := mem_romRun_bind (advRun A s.1) (fun y => finish s.1 y) s.2 z hz
  obtain ⟨hbit, hstate, hpk⟩ := finish_fields s.1 y.1 y.2 z hz
  rw [← hztr, hpk]
  refine ⟨⟨false, RState.init s.1.2.1.1, s.1.2.1.2, s.1.2.2, s.2⟩, ⟨s, hs, rfl, rfl⟩,
    (y.1.1.1.1.1, ⟨y.1.1.1.1.2, y.1.1.1.2, y.1.1.2, s.1.2.2 ++ y.1.2, y.2⟩), ?_, hbit, hstate⟩
  unfold runFrom
  unfold advRun at hy
  rw [support_map, Set.mem_image]
  exact ⟨y, hy, rfl⟩

/-- The lift holds. -/
theorem pendingInductionLift : PendingInductionLift C := lift_of_decomposes decomposes

/-! ## The bridge of the two carriers -/

/-- The world of the staged invariants under a joint state. -/
def dropBit (J : Joint C) : World C := ⟨J.state, J.signer, J.stagedLog, J.cache⟩

/-- The joint state of a world of the staged invariants and a bit. -/
def withBit (bit : Bool) (w : World C) : Joint C := ⟨bit, w.r, w.signer, w.log, w.cache⟩

/-- A marked step with the bit dropped is the run of the plain step on the world `dropBit J` of the
staged invariants. -/
theorem runFrom_erases {α : Type} {marked : MarkedM C α} {plain : RM C α} (he : Erases marked plain) (J : Joint C) :
    (fun z => (z.1, dropBit z.2)) <$> runFrom marked J = runW plain (dropBit J) := by
  rw [← he J.usedReadDefault]
  simp [runFrom, runW, romRun, dropBit, StateT.run_map, Functor.map_map]
  rfl

/-- A `Triple` of the staged invariants holds on the same marked step. -/
theorem Triple.marked {α : Type} {marked : MarkedM C α} {plain : RM C α} (he : Erases marked plain)
    {pre : World C → Prop} {post : α → World C → Prop} (h : Triple pre plain post) (J : Joint C) (hJ : pre (dropBit J))
    (z : α × Joint C) (hz : z ∈ support (runFrom marked J)) : post z.1 (dropBit z.2) := by
  refine h (dropBit J) hJ (z.1, dropBit z.2) ?_
  rw [← runFrom_erases he, support_map]
  exact ⟨z, hz, rfl⟩

/-- A step of the reduction in the marked run is the plain step, with the bit kept. -/
theorem runFrom_keep {α : Type} (m : RM C α) (J : Joint C) :
    runFrom (keep m) J = (fun z => (z.1, withBit J.usedReadDefault z.2)) <$> runW m (dropBit J) := by
  simp [runFrom, runW, romRun, keep, dropBit, withBit, StateT.run_map, Functor.map_map]
  rfl

/-! ## The run lemmas of a marked step -/

theorem mem_support_runFrom_pure {α : Type} {a : α} {J : Joint C} {z : α × Joint C}
    (hz : z ∈ support (runFrom (pure a : MarkedM C α) J)) : z = (a, J) := by
  rwa [runFrom_pure, support_pure] at hz

theorem mem_support_runFrom_bind {α β : Type} {x : MarkedM C α} {f : α → MarkedM C β} {J : Joint C}
    {z : β × Joint C} (hz : z ∈ support (runFrom (x >>= f) J)) :
    ∃ y ∈ support (runFrom x J), z ∈ support (runFrom (f y.1) y.2) := by
  rwa [runFrom_bind, mem_support_bind_iff] at hz

theorem mem_support_runFrom_keep {α : Type} {m : RM C α} {J : Joint C} {z : α × Joint C}
    (hz : z ∈ support (runFrom (keep m) J)) :
    ∃ y ∈ support (runW m (dropBit J)), z = (y.1, withBit J.usedReadDefault y.2) := by
  rw [runFrom_keep, support_map] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  exact ⟨y, hy, rfl⟩

theorem mem_support_runFrom_map {α β : Type} {g : α → β} {x : MarkedM C α} {J : Joint C} {z : β × Joint C}
    (hz : z ∈ support (runFrom (g <$> x) J)) : ∃ y ∈ support (runFrom x J), z = (g y.1, y.2) := by
  rw [map_eq_bind_pure_comp] at hz
  obtain ⟨y, hy, hz⟩ := mem_support_runFrom_bind hz
  exact ⟨y, hy, mem_support_runFrom_pure hz⟩

theorem dropBit_withBit (bit : Bool) (w : World C) : dropBit (withBit bit w) = w := rfl

/-- A vector computed in order keeps each predicate of the joint state that each entry keeps. -/
theorem runFrom_ofFnInOrder_inv {α : Type} (P : Joint C → Prop) (n : ℕ) (f : Fin n → MarkedM C α)
    (h : ∀ i J, P J → ∀ z ∈ support (runFrom (f i) J), P z.2) :
    ∀ J, P J → ∀ z ∈ support (runFrom (HashSig.ofFnInOrder n f) J), P z.2 := by
  unfold HashSig.ofFnInOrder
  suffices ∀ k acc hk J, P J → ∀ z ∈ support (runFrom (HashSig.ofFnInOrder.go n f k acc hk) J), P z.2 from
    this _ _ _
  intro k
  induction k with
  | zero =>
      intro acc hk J hJ z hz
      rw [HashSig.ofFnInOrder.go] at hz
      rw [mem_support_runFrom_pure hz]
      exact hJ
  | succ k ih =>
      intro acc hk J hJ z hz
      rw [HashSig.ofFnInOrder.go] at hz
      obtain ⟨y, hy, hz⟩ := mem_support_runFrom_bind hz
      exact ih _ _ y.2 (h _ J hJ y hy) z hz

end ThresholdLeanXmss.Reduction.ExposureProof
