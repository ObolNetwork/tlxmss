module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.Statements
public import VCVio.OracleComp.QueryTracking.RandomOracle.CachePartial

/-!
# The carrier of the invariants of the staged run of `R A`

A computation of the reduction runs on a world with four parts. They are the state of `R`, the
state of the staged signer, the log of the staged game and the cache of the random oracle.
`reachable_induction` carries a predicate on the world to the end of each reachable run.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.StagedRun

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open EthLib.Cryptography.SufCma (randomOracleModel runIn)
open LeanXmssStaged (RequestA AnswerA PublicKeyA StateA IdealKey schemeA)
open ThresholdLeanXmss.Tprf

variable {C : Committee}

/-! ## The world and the run -/

/-- The log of the staged game. -/
abbrev StagedLog := QueryLog (SufCma.SigningSpec RequestA AnswerA)

/-- The monad of the staged game around the reduction. -/
abbrev SignerM := StateT StateA (WriterT StagedLog (OracleComp (unifSpec + HashSpec)))

/-- The oracles of the reduction in the staged game, as `SufCma.game` gives them. -/
def signerImpl : QueryImpl StagedSpec SignerM :=
  QueryImpl.ofLift (unifSpec + HashSpec) SignerM + SufCma.signingOracle schemeA

/-- The state of `R`, of the staged signer, the log of the game and the cache of the oracle. -/
structure World (C : Committee) where
  r : RState C
  signer : StateA
  log : StagedLog
  cache : HashSpec.QueryCache

/-- The run of a computation of `R` from a world, in the random-oracle model. -/
def runW {α : Type} (m : RM C α) (w : World C) : ProbComp (α × World C) :=
  (fun z => (z.1.1.1.1, ⟨z.1.1.1.2, z.1.1.2, w.log ++ z.1.2, z.2⟩)) <$>
    (simulateQ HashSpec.romImpl ((simulateQ signerImpl (m.run w.r)).run w.signer).run).run w.cache

/-- Each run of `m` from a world in `pre` ends with a result and a world in `post`. -/
def Triple {α : Type} (pre : World C → Prop) (m : RM C α) (post : α → World C → Prop) : Prop :=
  ∀ w, pre w → ∀ z ∈ support (runW m w), post z.1 z.2

/-! ## The run of each part -/

theorem mem_support_runW_pure {α : Type} (a : α) (w : World C) (z : α × World C) :
    z ∈ support (runW (pure a : RM C α) w) ↔ z = (a, w) := by
  simp [runW]

theorem mem_support_runW_bind {α β : Type} (m : RM C α) (f : α → RM C β) (w : World C)
    (z : β × World C) :
    z ∈ support (runW (m >>= f) w) ↔ ∃ y ∈ support (runW m w), z ∈ support (runW (f y.1) y.2) := by
  simp only [runW, StateT.run_bind, simulateQ_bind, StateT.run_bind, WriterT.run_bind,
    simulateQ_map, StateT.run_map, support_map, support_bind, Set.mem_image, Set.mem_iUnion]
  constructor
  · rintro ⟨x, ⟨i, hi, x1, hx1, rfl⟩, rfl⟩
    exact ⟨_, ⟨i, hi, rfl⟩, x1, hx1, by simp only [List.append_assoc]⟩
  · rintro ⟨y, ⟨i, hi, rfl⟩, x1, hx1, rfl⟩
    exact ⟨_, ⟨i, hi, x1, hx1, rfl⟩, by simp only [List.append_assoc]⟩

/-- A run never shrinks the cache, and it only appends to the log. -/
theorem runW_mono {α : Type} (m : RM C α) (w : World C) (z : α × World C) (hz : z ∈ support (runW m w)) :
    w.cache ≤ z.2.cache ∧ ∃ added, z.2.log = w.log ++ added := by
  simp only [runW, support_map, Set.mem_image] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  exact ⟨OracleComp.le_snd_of_mem_support_run_unifFwdImpl_add_withCaching uniformSampleImpl _ hx, _, rfl⟩

/-! ## Triples -/

theorem Triple.pure {α : Type} {post : α → World C → Prop} (a : α) :
    Triple (post a) (pure a : RM C α) post := by
  intro w hw z hz
  rw [mem_support_runW_pure] at hz
  subst hz
  exact hw

theorem Triple.bind {α β : Type} {pre : World C → Prop} {mid : α → World C → Prop}
    {post : β → World C → Prop} {m : RM C α} {f : α → RM C β} (hm : Triple pre m mid)
    (hf : ∀ a, Triple (mid a) (f a) post) : Triple pre (m >>= f) post := by
  intro w hw z hz
  obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind m f w z).1 hz
  exact hf y.1 y.2 (hm w hw y hy) z hz

theorem Triple.mono {α : Type} {pre pre' : World C → Prop} {post post' : α → World C → Prop}
    {m : RM C α} (h : Triple pre m post) (hpre : ∀ w, pre' w → pre w)
    (hpost : ∀ a w, post a w → post' a w) : Triple pre' m post' :=
  fun w hw z hz => hpost _ _ (h w (hpre w hw) z hz)

theorem Triple.get {post : RState C → World C → Prop} :
    Triple (fun w => post w.r w) (get : RM C (RState C)) post := by
  intro w hw z hz
  simp only [runW, StateT.run_get, simulateQ_pure, StateT.run_pure, WriterT.run_pure, support_map,
    support_pure, Set.image_singleton, Set.mem_singleton_iff] at hz
  subst hz
  simpa using hw

theorem Triple.modify {post : Unit → World C → Prop} (g : RState C → RState C) :
    Triple (fun w => post () { w with r := g w.r }) (modify g : RM C Unit) post := by
  intro w hw z hz
  simp only [runW, StateT.run_modify, simulateQ_pure, StateT.run_pure, WriterT.run_pure, support_map,
    support_pure, Set.image_singleton, Set.mem_singleton_iff] at hz
  subst hz
  simpa using hw

/-- A coin or a hash call of `R` runs in the random-oracle model, with no other change. -/
theorem mem_support_runW_query (t : (unifSpec + HashSpec).Domain) (w : World C)
    (z : (unifSpec + HashSpec).Range t × World C) :
    z ∈ support (runW (liftM (liftM (StagedSpec.query (.inl t)) : OracleComp StagedSpec _) : RM C _) w) ↔
      ∃ c, (z.1, c) ∈ support ((HashSpec.romImpl t).run w.cache) ∧ z.2 = { w with cache := c } := by
  simp [runW, signerImpl]
  erw [WriterT.run_monadLift', simulateQ_map, simulateQ_spec_query]
  rw [StateT.run_map]
  constructor
  · rintro ⟨a, b, c, h, rfl⟩
    have h' : ((a, b), c) ∈ support ((fun p => ((p.1, (∅ : StagedLog)), p.2)) <$>
        (HashSpec.romImpl t).run w.cache) := h
    rw [support_map] at h'
    obtain ⟨⟨a', c'⟩, h'', heq⟩ := h'
    simp only [Prod.mk.injEq] at heq
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
    exact ⟨c', h'', by simp⟩
  · rintro ⟨c, h, hz⟩
    refine ⟨z.1, ∅, c, ?_, ?_⟩
    · change ((z.1, (∅ : StagedLog)), c) ∈ support ((fun p => ((p.1, (∅ : StagedLog)), p.2)) <$>
        (HashSpec.romImpl t).run w.cache)
      rw [support_map]
      exact ⟨(z.1, c), h, rfl⟩
    · obtain ⟨z1, z2⟩ := z
      simp only at hz
      subst hz
      simp

/-- A request of `R` runs the staged signer and adds one entry to the log. -/
theorem mem_support_runW_requestA (request : RequestA) (w : World C) (z : Option AnswerA × World C) :
    z ∈ support (runW (requestA request : RM C _) w) ↔
      ∃ signer cache, ((z.1, signer), cache) ∈
          support ((simulateQ HashSpec.romImpl (schemeA.sign w.signer request)).run w.cache) ∧
        z.2 = { w with signer, log := w.log ++ [⟨request, z.1⟩], cache } := by
  simp [runW, signerImpl, requestA, SufCma.signingOracle]
  constructor
  · rintro ⟨a, b, c, h, rfl⟩
    exact ⟨b, c, h, rfl⟩
  · rintro ⟨b, c, h, hz⟩
    refine ⟨z.1, b, c, h, ?_⟩
    obtain ⟨z1, z2⟩ := z
    simp only at hz
    subst hz
    rfl

/-- A computation of coins, lifted into `R`, changes no part of the world. -/
theorem runW_probComp {α : Type} (oa : ProbComp α) (w : World C) (z : α × World C)
    (hz : z ∈ support (runW (liftM (liftM oa : OracleComp StagedSpec α) : RM C α) w)) : z.2 = w := by
  induction oa using OracleComp.inductionOn generalizing z with
  | pure a =>
      simp only [liftM_pure] at hz
      rw [mem_support_runW_pure] at hz
      rw [hz]
  | query_bind n k ih =>
      simp only [liftM_bind] at hz
      obtain ⟨y, hy, hz⟩ := (mem_support_runW_bind _ _ _ _).1 hz
      have hy' : y ∈ support (runW (liftM (liftM (StagedSpec.query (.inl (.inl n))) :
          OracleComp StagedSpec _) : RM C _) w) := hy
      obtain ⟨c, hc, hy2⟩ := (mem_support_runW_query (.inl n) w y).1 hy'
      have hcache : c = w.cache := unifFwdImpl.snd_eq_of_mem_support_run n w.cache hc
      rw [hcache] at hy2
      rw [hy2] at hz
      exact ih y.1 z hz

theorem Triple.probComp {α : Type} {post : α → World C → Prop} (oa : ProbComp α) :
    Triple (fun w => ∀ a, post a w) (liftM (liftM oa : OracleComp StagedSpec α) : RM C α) post := by
  intro w hw z hz
  rw [runW_probComp oa w z hz]
  exact hw z.1

/-- The run of each query of a computation by a handler of `R` keeps a predicate on the world. -/
theorem Triple.simulateQ {ι : Type} {spec : OracleSpec ι} (impl : QueryImpl spec (RM C))
    (inv : World C → Prop) (h : ∀ t, Triple inv (impl t) fun _ => inv) {α : Type}
    (oa : OracleComp spec α) : Triple inv (simulateQ impl oa) fun _ => inv := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact Triple.pure (post := fun _ => inv) a
  | query_bind t k ih =>
      rw [simulateQ_bind, simulateQ_spec_query]
      exact Triple.bind (h t) fun a => ih a

theorem Triple.get_bind {α : Type} {pre : World C → Prop} {post : α → World C → Prop}
    {f : RState C → RM C α} (h : ∀ st, Triple (fun w => pre w ∧ w.r = st) (f st) post) :
    Triple pre ((MonadState.get : RM C (RState C)) >>= f) post :=
  (Triple.bind (Triple.get (post := fun st w => pre w ∧ w.r = st)) h).mono (fun _ hw => ⟨hw, rfl⟩)
    fun _ _ h => h

/-- A vector computed in order keeps each predicate that each entry keeps. -/
theorem Triple.ofFnInOrder {inv : World C → Prop} {α : Type} (n : ℕ) (f : Fin n → RM C α)
    (h : ∀ i, Triple inv (f i) fun _ => inv) : Triple inv (HashSig.ofFnInOrder n f) fun _ => inv := by
  unfold HashSig.ofFnInOrder
  suffices ∀ k acc hk, Triple inv (HashSig.ofFnInOrder.go n f k acc hk) fun _ => inv from this _ _ _
  intro k
  induction k with
  | zero => exact fun acc hk => Triple.pure (post := fun _ => inv) _
  | succ k ih =>
      intro acc hk
      rw [HashSig.ofFnInOrder.go]
      exact Triple.bind (h _) fun _ => ih _ _

/-! ## The carrier -/

/-- The run of `R A` as one computation of `R`. -/
def runRM (A : Tsig.Adversary HashSpec C) (pk : PublicKeyA) : RM C Tsig.Forgery :=
  (liftM (liftM (simulator C).init : OracleComp StagedSpec _) : RM C _) >>= fun sim =>
    modify (fun _ => RState.init sim) >>= fun _ =>
      simulateQ (ownR (C := C) + operatorR (C := C) pk) (A.main (publicOutput pk))

theorem runR_eq (A : Tsig.Adversary HashSpec C) (pk : PublicKeyA) (r : RState C) :
    runR A pk = (runRM A pk).run r := by
  simp [runR, runRM, StateT.run_bind, StateT.run_modify]

/-- A predicate on the world that holds after key generation and that each answer of `R` keeps
holds at the end of each reachable run. The verification and the signature of the
staged signer after the game run from the cache at the end. -/
theorem reachable_induction (A : Tsig.Adversary HashSpec C) (inv : PublicKeyA → World C → Prop)
    (hstart : ∀ keys cache sim, (keys, cache) ∈ support ((simulateQ HashSpec.romImpl schemeA.keyGen).run ∅) →
      inv keys.1 ⟨RState.init sim, keys.2, [], cache⟩)
    (hstep : ∀ pk t, Triple (inv pk) ((ownR (C := C) + operatorR (C := C) pk) t) fun _ => inv pk)
    (trace : StagedTrace C) (h : Reachable A trace) :
    ∃ w, inv trace.publicKey w ∧ trace.state = w.r ∧ trace.stagedLog = w.log ∧
      ∃ cache, (trace.verified, cache) ∈ support ((simulateQ HashSpec.romImpl
          (schemeA.verify trace.publicKey trace.output.message trace.output.signature)).run w.cache) ∧
        ∃ result, result ∈ support ((simulateQ HashSpec.romImpl (liftM (Internal.signWithTrials
            Unforgeability.H (w.signer.key.prf Unforgeability.H) w.signer.secretKey
            trace.forgery.signature.leafIndex trace.forgery.message (hashTrials Unforgeability.H)) :
              OracleComp (unifSpec + HashSpec) _)).run cache) ∧
          trace.canonical = result.1.1.toOption := by
  unfold Reachable at h
  rw [SufCma.runIn_randomOracleModel] at h
  unfold stagedShadow at h
  simp only [simulateQ_bind, simulateQ_pure, StateT.run'_eq, StateT.run_bind, StateT.run_pure,
    support_map, support_bind, Set.mem_image, Set.mem_iUnion, support_pure, Set.mem_singleton_iff,
    exists_prop] at h
  obtain ⟨_, ⟨⟨keys, c₁⟩, hkeys, ⟨x, c₂⟩, hx, ⟨verified, c₃⟩, hv, canon, hcanon, rfl⟩, rfl⟩ := h
  rw [runR_eq A keys.1 x.1.1.2] at hx
  let w₀ : World C := ⟨x.1.1.2, keys.2, [], c₁⟩
  have hmem : (x.1.1.1, (⟨x.1.1.2, x.1.2, [] ++ x.2, c₂⟩ : World C)) ∈ support (runW (runRM A keys.1) w₀) := by
    simp only [runW, support_map, Set.mem_image]
    exact ⟨(x, c₂), hx, rfl⟩
  have htriple : Triple (fun w => w.signer = keys.2 ∧ w.log = [] ∧ w.cache = c₁) (runRM A keys.1)
      fun _ => inv keys.1 := by
    refine (Triple.bind (Triple.probComp (post := fun sim w => inv keys.1 { w with r := RState.init sim }) _)
      fun sim => Triple.bind (Triple.modify (post := fun _ => inv keys.1) fun _ => RState.init sim)
        fun _ => Triple.simulateQ _ _ (hstep keys.1) _).mono ?_ fun _ _ h => h
    rintro ⟨r, signer, log, cache⟩ ⟨h₁, h₂, h₃⟩ sim
    simp only at h₁ h₂ h₃
    subst h₁ h₂ h₃
    exact hstart keys cache sim hkeys
  exact ⟨_, htriple w₀ ⟨rfl, rfl, rfl⟩ _ hmem, rfl, (List.nil_append _).symm, c₃, hv, canon, hcanon, rfl⟩

end ThresholdLeanXmss.Reduction.StagedRun
