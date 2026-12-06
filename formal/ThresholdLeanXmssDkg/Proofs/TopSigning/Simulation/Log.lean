module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Simulation.Named

/-!
# The log of the named run of Game 4

The ideal world only adds to its log (`deriveIdeal_log_prefix`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Mpc

open OracleComp OracleSpec
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)

/-- A relation between the first state of a computation with two states over a log and the state
of an outer handler holds after the run when each step of the inner handler keeps it. -/
private theorem simulateQ_run_layers_inv {ι κ : Type} {spec : OracleSpec.{0, 0} ι} {spec₁ : OracleSpec.{0, 0} κ}
    {F S W τ : Type} [EmptyCollection W] [Append W] [LawfulAppend W]
    (outer : QueryImpl spec₁ (StateT τ ProbComp))
    (inner : QueryImpl spec (StateT F (StateT S (WriterT W (OracleComp spec₁)))))
    (Inv : F → τ → Prop)
    (hstep : ∀ t f s q, Inv f q →
      ∀ z ∈ support ((simulateQ outer (((inner t).run f).run s).run).run q), Inv z.1.1.1.2 z.2)
    {α : Type} (oa : OracleComp spec α) (f : F) (s : S) (q : τ) (h : Inv f q)
    {z : (((α × F) × S) × W) × τ}
    (hz : z ∈ support ((simulateQ outer (((simulateQ inner oa).run f).run s).run).run q)) :
    Inv z.1.1.1.2 z.2 := by
  induction oa using OracleComp.inductionOn generalizing f s q z with
  | pure x =>
    simp only [simulateQ_pure, StateT.run_pure, WriterT.run_pure', support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    exact h
  | query_bind t k ih =>
    rw [simulateQ_query_bind, StateT.run_bind, StateT.run_bind, WriterT.run_bind', simulateQ_bind,
      StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    rw [simulateQ_map, StateT.run_map, support_map] at hz
    obtain ⟨z', hz', rfl⟩ := hz
    exact ih _ y.1.1.1.2 y.1.1.2 y.2 (hstep t f s q h y hy) (z := z') hz'

variable {X : Type} [DecidableEq X] (Dset : Set HashInput)

private theorem deriveIdeal_preservesLog (l : List HashInput) :
    QueryImpl.PreservesInv (deriveIdealImpl (X := X) Dset) fun s => l <+: s.log := by
  intro t s hs z hz
  rcases t with (n | t) | x
  · simp only [deriveIdealImpl, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact hs
  · simp only [deriveIdealImpl, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨r, -, rfl⟩ := hz
    split_ifs
    · exact hs.trans (List.prefix_append _ _)
    · exact hs
  · simp only [deriveIdealImpl, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨r, -, rfl⟩ := hz
    exact hs

/-- The ideal world only adds to its log. -/
private theorem deriveIdeal_log_prefix {α : Type} (oa : OracleComp (DeriveOverSpec X) α) (s : DeriveState X)
    {z : α × DeriveState X}
    (hz : z ∈ support ((simulateQ (deriveIdealImpl Dset ∘ₛ deriveOverImpl) oa).run s)) :
    s.log <+: z.2.log :=
  simulateQ_run_preservesInv _ _ (QueryImpl.PreservesInv.compose (deriveIdeal_preservesLog Dset s.log))
    oa s (List.prefix_refl _) z hz

/-- The run of a lift into one more state keeps the first state. -/
theorem run_lift_layers {m : Type → Type} [Monad m] [LawfulMonad m] {F S W : Type}
    [EmptyCollection W] [Append W] [LawfulAppend W] {α : Type}
    (x : StateT S (WriterT W m) α) (f : F) (s : S) :
    (((StateT.lift x : StateT F (StateT S (WriterT W m)) α).run f).run s).run =
      (fun p => (((p.1.1, f), p.1.2), p.2)) <$> (x.run s).run := by
  simp [StateT.run_lift]

end ThresholdLeanXmss.Mpc

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} (D : Coalition C) (Dset : Set HashInput)

/-- Each hash call of the forger in `calls` in the set `Dset` is in the log. -/
private def CallsLogged (calls : List (unifSpec + HashSpec).Domain) (s : DeriveState (TopX C D)) : Prop :=
  ∀ t, Sum.inr t ∈ calls → t ∈ Dset → t ∈ s.log

private theorem callsLogged_of_prefix {calls : List (unifSpec + HashSpec).Domain} {s s' : DeriveState (TopX C D)}
    (h : CallsLogged D Dset calls s) (hs : s.log <+: s'.log) : CallsLogged D Dset calls s' :=
  fun t ht htD => hs.subset (h t ht htD)

private theorem simulateQ_forgerOver_inr (t : HashInput) :
    simulateQ (deriveIdealImpl Dset ∘ₛ deriveOverImpl) (forgerOver (X := TopX C D) (.inr t)) =
      deriveIdealImpl Dset (.inl (.inr t)) := by
  simp [forgerOver, deriveOverImpl]

private theorem callImplOver_logged (hash : Tsig.Hash C (OracleComp (DeriveOverSpec (TopX C D))))
    (answer : Tsig.SignerState C → (request : TopRequest C) →
      OracleComp (DeriveOverSpec (TopX C D)) ((TopSessionSpec C request × Bool) × Tsig.SignerState C))
    (t : ((unifSpec + HashSpec) + (Tsig.OperatorSpec C + TopSessionSpec C)).Domain)
    (f : List (unifSpec + HashSpec).Domain × Bool) (st : Tsig.SignerState C) (q : DeriveState (TopX C D))
    (h : CallsLogged D Dset f.1 q)
    (z : (((((unifSpec + HashSpec) + (Tsig.OperatorSpec C + TopSessionSpec C)).Range t ×
      (List (unifSpec + HashSpec).Domain × Bool)) × Tsig.SignerState C) ×
        QueryLog (Tsig.OperatorSpec C)) × DeriveState (TopX C D))
    (hz : z ∈ support ((simulateQ (deriveIdealImpl Dset ∘ₛ deriveOverImpl)
      (((callImplOver hash forgerOver answer t).run f).run st).run).run q)) :
    CallsLogged D Dset z.1.1.1.2.1 z.2 := by
  rcases t with t | request | request
  · have e : (((callImplOver hash forgerOver answer (.inl t)).run f).run st).run =
        (fun a => (((a, (t :: f.1, f.2)), st), ∅)) <$> forgerOver t := by
      simp [callImplOver, StateT.run_monadLift]
    rw [e, simulateQ_map, StateT.run_map, support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    have hpre := deriveIdeal_log_prefix Dset _ q hy
    intro t' ht' htD
    rcases List.mem_cons.1 ht' with e' | ht'
    · subst e'
      rw [simulateQ_forgerOver_inr] at hy
      simp only [deriveIdealImpl, StateT.run_mk, support_map, Set.mem_image] at hy
      obtain ⟨r, -, rfl⟩ := hy
      simp [htD]
    · exact hpre.subset (h t' ht' htD)
  · rw [show (((callImplOver hash forgerOver answer (.inr (.inl request))).run f).run st).run =
        (((StateT.lift (staticOperators hash request) :
          StateT (List (unifSpec + HashSpec).Domain × Bool) (GameM _ C) _).run f).run st).run from rfl,
      run_lift_layers, simulateQ_map, StateT.run_map, support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    exact callsLogged_of_prefix D Dset h (deriveIdeal_log_prefix Dset _ q (z := y) hy)
  · have e : (((callImplOver hash forgerOver answer (.inr (.inr request))).run f).run st).run =
        (fun r => (((r.1.1, (f.1, f.2 || r.1.2)), r.2), ∅)) <$> answer st request := by
      simp [callImplOver]
    rw [e, simulateQ_map, StateT.run_map, support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    exact callsLogged_of_prefix D Dset h (deriveIdeal_log_prefix Dset _ q (z := y) hy)

private theorem callRunOver_logged (hash : Tsig.Hash C (OracleComp (DeriveOverSpec (TopX C D)))) {α : Type}
    (makeTop : Tsig.Dealer C → OracleComp (DeriveOverSpec (TopX C D)) (GenTree × α))
    (answer : α → GenTree → Tsig.SignerState C → (request : TopRequest C) →
      OracleComp (DeriveOverSpec (TopX C D)) ((TopSessionSpec C request × Bool) × Tsig.SignerState C))
    (B : TopForger HashSpec C) (out : Tsig.PublicOutput) (st : Tsig.SignerState C)
    (q : DeriveState (TopX C D)) (y : List (unifSpec + HashSpec).Domain × DeriveState (TopX C D))
    (hy : y ∈ support ((simulateQ (deriveIdealImpl Dset ∘ₛ deriveOverImpl)
      (callRunOver hash D forgerOver makeTop answer B out st)).run q)) :
    CallsLogged D Dset y.1 y.2 := by
  unfold callRunOver at hy
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hy
  obtain ⟨⟨⟨top, values⟩, q₁⟩, -, hy⟩ := hy
  dsimp only at hy
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hy
  obtain ⟨⟨⟨⟨⟨forgery, calls, bound⟩, st'⟩, log⟩, q₂⟩, hp, hy⟩ := hy
  dsimp only at hy
  have hcalls : CallsLogged D Dset calls q₂ := by
    rw [StateT.run_bind, StateT.run_bind, WriterT.run_bind', simulateQ_bind, StateT.run_bind,
      mem_support_bind_iff] at hp
    obtain ⟨y₁, hy₁, hp⟩ := hp
    rw [run_lift_layers, simulateQ_map, StateT.run_map, support_map] at hy₁
    obtain ⟨y₀, -, rfl⟩ := hy₁
    rw [simulateQ_map, StateT.run_map, support_map] at hp
    obtain ⟨p', hp', e⟩ := hp
    have := simulateQ_run_layers_inv (deriveIdealImpl Dset ∘ₛ deriveOverImpl)
      (callImplOver hash forgerOver (answer values top)) (fun f q => CallsLogged D Dset f.1 q)
      (fun t f s q h z hz => callImplOver_logged D Dset hash _ t f s q h z hz) _ _ _ _
      (fun t ht => by simp at ht) hp'
    simp only [Prod.ext_iff] at e
    obtain ⟨e1, e2⟩ := e
    simp only [Prod.map] at e1
    rw [← e2, ← e1.1.1.2.1]
    exact this
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hy
  obtain ⟨⟨_, q₃⟩, hq₃, hy⟩ := hy
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
  subst hy
  have hpre := deriveIdeal_log_prefix Dset _ q₂ hq₃
  exact callsLogged_of_prefix D Dset hcalls hpre

variable (u : {n : KeyName C // Hidden D n} → Seed)

/-- **The named run log** contains each charged byte input in the run's output. -/
private theorem namedCalls_log (B : TopForger HashSpec C) (publicParam : BitVec 128) (w : SeedPriv C)
    (s₀ : DeriveState (TopX C D)) :
    ∀ z ∈ support ((simulateQ (deriveIdealImpl Dset) (namedCalls D u B publicParam w)).run s₀),
      ∀ t ∈ z.1, t ∈ Dset → t ∈ z.2.log := by
  intro z hz t ht htD
  rw [namedCalls, ← QueryImpl.simulateQ_compose, simulateQ_map, StateT.run_map, support_map] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  rw [simulateQ_bind, StateT.run_bind] at hy
  generalize (simulateQ (deriveIdealImpl Dset ∘ₛ deriveOverImpl) (Tsig.topTree (namedOver D u)
    (Tsig.lanes2 publicParam) (mergePriv D w (placePriv D u)).term)).run s₀ = first at hy
  rw [support_bind, Set.mem_iUnion₂] at hy
  obtain ⟨p₁, -, hy⟩ := hy
  rw [simulateQ_bind, StateT.run_bind, support_bind, Set.mem_iUnion₂] at hy
  obtain ⟨p₂, hc, hy⟩ := hy
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
  subst hy
  obtain ⟨x, hx, e⟩ := List.mem_filterMap.1 ht
  rcases x with x | x
  · simp at e
  · simp only [Sum.getRight?_inr, Option.some.injEq] at e
    subst e
    exact callRunOver_logged D Dset _ _ _ B _ _ p₁.2 p₂ hc x hx htD

variable (Th : HashInput → HashOutput)

/-- **The named run count** bounds charged queries on placeholders by the forger's own hash
budget. -/
def TopNamedCount : Prop :=
  ∀ (B : TopForger HashSpec C) (q : ℕ),
    (∀ out, IsQueryBoundP (B.main out) (IsTopForgerHash HashSpec C) q) →
    ∀ (u : {n : KeyName C // Hidden D n} → Seed) (publicParam : BitVec 128) (w : SeedPriv C),
      TopPlaceholders D w u → IsQueryBoundP (namedCalls D u B publicParam w) (TopCharged D w) q

/-- The count and the log of the named run from its count. -/
private theorem topNamedCountLog_of_count (h : TopNamedCount D) : TopNamedCountLog D Th :=
  fun B q hq u publicParam w hu =>
    ⟨h B q hq u publicParam w hu, namedCalls_log D (topDset D w) u B publicParam w _⟩

/-- The named run logs its charged outputs, so its query count suffices for the hidden query
bound. -/
theorem topHiddenCallBound_of_count (hn : C.n ≤ 32) (h : ∀ D : Coalition C, TopNamedCount D) :
    TopHiddenCallBound (C := C) Th :=
  topHiddenCallBound_of_countLog Th hn fun D => topNamedCountLog_of_count D Th (h D)

end ThresholdLeanXmss.Dkg.TreeGeneration
