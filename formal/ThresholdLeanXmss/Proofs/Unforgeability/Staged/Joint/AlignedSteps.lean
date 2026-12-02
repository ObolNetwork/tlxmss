module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.Joint.AlignedRun

/-!
# The step contracts from the step theorems of the handlers

A step theorem of a handler is on the caches, the seeds of the joint state and the joint suffix.

It gives the step contract of the aligned coupling, with the log and the trace of the relation.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace LeanXmssStaged.CappedChain

open OracleComp OracleSpec OracleComp.ProgramLogic.Relational
open XmssSecurity (Digest HashSpec OracleWorld)
open XmssSecurity.FirstLaneOracleSimulation (ActionTrace ObservedAction CombinedHit eagerTraceImpl)
open XmssSecurity.CappedChain
open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability hiding Forgery

/-- A trace of the first lane in the joint world has no reveal of a seed. -/
theorem reveal_inr_not_mem_map_inl (trace : ActionTrace GlobalChainValueIndex) (i : SI)
    (v : Digest) :
    ObservedAction.chain (.reveal (Sum.inr i) v) ∉
      trace.map (LeanXmssStaged.ObservedAction.reindex (Sum.inl : _ → JointIndex)) := by
  intro hmem
  obtain ⟨action, -, haction⟩ := List.mem_map.1 hmem
  rcases action with action | ⟨index, target⟩ | ⟨index, value⟩ <;>
    simp [LeanXmssStaged.ObservedAction.reindex] at haction

/-! ## The own hash call -/

/-- An own hash call couples on the caches. From aligned caches, the joint trace has a hit.

Else the parts of the good case hold, one on each line of the post. -/
def OwnHashCouples (r : RightStart) (seeds : SeedTable) (chain : GlobalChainValueIndex → Digest)
    (x : HashSig.HashInput) : Prop :=
  ∀ (left : RightState) (right : JointState) (pre : ActionTrace JointIndex),
    CacheAligned (r.withSeeds seeds).key r.key.publicParam (some r.commitmentWords) left right →
    OpenedTrue seeds right →
    (∀ i, right.opened i = none → ∀ v, ObservedAction.chain (.reveal (Sum.inr i) v) ∉ pre) →
    RelTriple
      ((simulateQ (eagerTraceImpl chain)
        ((rightImpl (r.withSeeds seeds) (.inl (.inr x))).run left)).run)
      ((simulateQ (eagerTraceImpl (jointTable chain seeds)) (jointOwnHash r x right)).run)
      (fun a c => CombinedHit (jointTable chain seeds) (pre ++ c.2) ∨
        -- The replies are equal, and the caches stay aligned.
        (a.1.1 = c.1.1 ∧
          CacheAligned (r.withSeeds seeds).key r.key.publicParam (some r.commitmentWords) a.1.2
            c.1.2 ∧
          -- The joint state keeps its seeds and its log.
          c.1.2.opened = right.opened ∧ c.1.2.right.log = right.right.log ∧
          -- The middle suffix embeds in the joint suffix, and the joint suffix reveals no seed.
          Embeds a.2 c.2 ∧ ∀ i v, ObservedAction.chain (.reveal (Sum.inr i) v) ∉ c.2))

-- These field lemmas have free arguments, so the kernel does not compare the caches.
theorem withHash_opened (s : JointState) (h : SimHash) : (s.withHash h).opened = s.opened := rfl

theorem withHash_log (s : JointState) (h : SimHash) : (s.withHash h).right.log = s.right.log := rfl

/-- A step of the seed simulator keeps the seeds and the log of the joint state. -/
theorem onSeedHash_support_state (table : JointIndex → Digest) (s : JointState)
    (step : OracleComp (XmssSecurity.FirstLaneOracleSimulation.World SI)
      (HashSig.HashOutput × SimHash)) :
    ∀ c ∈ support ((simulateQ (eagerTraceImpl table) (onSeedHash s step)).run),
      c.1.2.opened = s.opened ∧ c.1.2.right.log = s.right.log := by
  intro c hc
  unfold onSeedHash at hc
  rw [eagerTrace_run_map, support_map] at hc
  obtain ⟨z, -, rfl⟩ := hc
  exact ⟨withHash_opened s z.1.2, withHash_log s z.1.2⟩

/-- An own hash call that names a seed keeps the seeds and the log of the joint state. -/
theorem jointNamed_support_state (table : JointIndex → Digest) (x : HashSig.HashInput) (i : SI)
    (d : Xmss.Digest) (known : SimM SimHash HashSig.HashOutput) (s : JointState) :
    ∀ c ∈ support ((simulateQ (eagerTraceImpl table) (jointNamed x i d known s)).run),
      c.1.2.opened = s.opened ∧ c.1.2.right.log = s.right.log := by
  intro c hc
  unfold jointNamed at hc
  split at hc
  · split at hc
    · exact onSeedHash_support_state table s _ c hc
    · exact onSeedHash_support_state table s _ c hc
  · exact onSeedHash_support_state table s _ c hc

/-- An own hash call that names the true seed of an index with no reveal is a joint hit. -/
theorem jointOwnHash_support_hit (r : RightStart) (seeds : SeedTable)
    (chain : GlobalChainValueIndex → Digest) (x : HashSig.HashInput) (i : SI) (s : JointState)
    (pre : ActionTrace JointIndex) (hnames : NamesTrueSeed seeds x i)
    (hopened : s.opened i = none)
    (hpre : ∀ v, ObservedAction.chain (.reveal (Sum.inr i) v) ∉ pre) :
    ∀ c ∈ support ((simulateQ (eagerTraceImpl (jointTable chain seeds)) (jointOwnHash r x s)).run),
      CombinedHit (jointTable chain seeds) (pre ++ c.2) := by
  have hnamed : ∀ known : SimM SimHash HashSig.HashOutput,
      ∀ c ∈ support ((simulateQ (eagerTraceImpl (jointTable chain seeds))
        (jointNamed x i (HashSig.ofDigestLanes (seeds i)) known s)).run),
        CombinedHit (jointTable chain seeds) (pre ++ c.2) := fun known c hc => by
    unfold jointNamed onSeedHash at hc
    simp only [hopened] at hc
    rw [eagerTrace_run_map, jointGuessHash_run] at hc
    simp only [support_map, Set.mem_image] at hc
    obtain ⟨_, ⟨z, -, rfl⟩, rfl⟩ := hc
    exact combinedHit_of_probeHitAt ⟨pre, Sum.inr i, _, by
      rw [seedBits_ofDigestLanes]
      rfl, hpre⟩
  rcases hnames with ⟨p, e, rfl, rfl⟩ | ⟨p, layer, e, suffix, rfl, rfl⟩
  · intro c hc
    rw [jointOwnHash_commitment r s (commitmentParts_commitmentInput p e _)] at hc
    exact hnamed _ c hc
  · intro c hc
    have hinput : baseInput p layer e (HashSig.ofDigestLanes (seeds (seedIndex layer e))) suffix =
        BaseKey.input (p, layer, e, suffix) (HashSig.ofDigestLanes (seeds (seedIndex layer e))) :=
      rfl
    rw [hinput, jointOwnHash_base r s (commitmentParts_input _ _) (baseParts_input _ _)] at hc
    exact hnamed _ c hc

/-- An own hash call of the adversary in the joint program is `jointOwnHash`. -/
theorem jointImpl_ownHash (r : RightStart) (x : HashSig.HashInput) (s : JointState) :
    (jointImpl r (.inl (.inr x))).run s = jointOwnHash r x s := rfl

/-- The step contract of an own hash call, from its step theorem on the caches. -/
theorem stepCouples_of_ownHashCouples {r : RightStart} {seeds : SeedTable}
    {chain : GlobalChainValueIndex → Digest} {x : HashSig.HashInput}
    (h : OwnHashCouples r seeds chain x) : StepCouples r seeds chain (.inl (.inr x)) := by
  intro left right middle joint haligned
  have hstep := relTriple_post_mono (relTriple_with_support
    (h left right joint haligned.cache haligned.opened haligned.unrevealed))
    (R' := fun a c => (CombinedHit (jointTable chain seeds) (joint ++ c.2) ∨
        (a.1.1 = c.1.1 ∧
          CacheAligned (r.withSeeds seeds).key r.key.publicParam (some r.commitmentWords) a.1.2
            c.1.2 ∧
          c.1.2.opened = right.opened ∧ c.1.2.right.log = right.right.log ∧
          Embeds a.2 c.2 ∧ ∀ i v, ObservedAction.chain (.reveal (Sum.inr i) v) ∉ c.2)) ∧
      ∀ i, NamesTrueSeed seeds x i → right.opened i = none →
        CombinedHit (jointTable chain seeds) (joint ++ c.2))
    fun a c hpost => ⟨hpost.1, fun i hnames hnone =>
      jointOwnHash_support_hit r seeds chain x i right joint hnames hnone
        (haligned.unrevealed i hnone) c hpost.2.2⟩
  rw [jointImpl_ownHash]
  refine relTriple_post_mono hstep ?_
  rintro a c ⟨hpost, hhidden⟩
  rcases hpost with hhit | ⟨hreply, hcache, hopened, hlog, hembeds, hreveal⟩
  · exact Or.inl hhit
  by_cases hguess : ∃ i, NamesTrueSeed seeds x i ∧ right.opened i = none
  · obtain ⟨i, hnames, hnone⟩ := hguess
    exact Or.inl (hhidden i hnames hnone)
  refine Or.inr ⟨hreply, ⟨⟨hcache, fun i v hv => haligned.opened i v (hopened ▸ hv), ?_, ?_,
    haligned.embeds.append hembeds⟩, fun i hi => Or.inl (hopened ▸ hi), ?_⟩⟩
  · intro i hi v hmem
    rcases List.mem_append.1 hmem with hmem | hmem
    · exact haligned.unrevealed i (hopened ▸ hi) v hmem
    · exact hreveal i v hmem
  · intro e he
    obtain ⟨m, hm⟩ := haligned.logged e (hopened ▸ he)
    refine ⟨m, ?_⟩
    rw [hcache.2.2.1, hlog, ← haligned.cache.2.2.1]
    exact hm
  · intro x' output i hmem hnames hnone
    obtain ⟨rfl, -⟩ : x' = x ∧ output = a.1.1 := by
      simpa [eventOf] using hmem
    exact hguess ⟨i, hnames, hnone⟩

/-! ## A request -/

/-- The reply to a request gives the seed of index `i`.

It is a successful opening of a bottom key with the seed of the table, or the data of a bottom tree.
-/
def Discloses (seeds : SeedTable) (q : RequestA) (reply : Option AnswerA) (i : SI) : Prop :=
  (∃ e m, q = .opening e m ∧ i = seedIndex .bottom e ∧
    reply = some (.opening e (HashSig.ofDigestLanes (seeds i)))) ∨
  ∃ b data, q = .tree b ∧ i = seedIndex .top (ofTopIndex b) ∧ reply = some (.tree data)

/-- The answer to a request couples on aligned caches. The joint trace has a hit.

Else the replies are equal and the caches stay aligned, with one of two outcomes. -/
def AnswerCouples (r : RightStart) (seeds : SeedTable) (chain : GlobalChainValueIndex → Digest)
    (q : RequestA) : Prop :=
  ∀ (left : RightState) (right : JointState) (pre : ActionTrace JointIndex),
    CacheAligned (r.withSeeds seeds).key r.key.publicParam (some r.commitmentWords) left right →
    OpenedTrue seeds right →
    (∀ i, right.opened i = none → ∀ v, ObservedAction.chain (.reveal (Sum.inr i) v) ∉ pre) →
    RelTriple
      ((simulateQ (eagerTraceImpl chain) (rightAnswer (r.withSeeds seeds) left q)).run)
      ((simulateQ (eagerTraceImpl (jointTable chain seeds)) (jointAnswer r right q)).run)
      (fun a c => CombinedHit (jointTable chain seeds) (pre ++ c.2) ∨
        (a.1.1 = c.1.1 ∧
          CacheAligned (r.withSeeds seeds).key r.key.publicParam (some r.commitmentWords) a.1.2
            c.1.2 ∧
          -- The joint state keeps its seeds, and the joint suffix is the moved middle suffix.
          ((c.1.2.opened = right.opened ∧
              c.2 = a.2.map (LeanXmssStaged.ObservedAction.reindex Sum.inl)) ∨
            -- The reply gives one seed, and the joint state records its true value.
            --
            -- The joint suffix ends with the one reveal of that seed.
            ∃ i, Discloses seeds q a.1.1 i ∧
              c.1.2.opened = Function.update right.opened i (some (seeds i)) ∧
              c.2 = a.2.map (LeanXmssStaged.ObservedAction.reindex Sum.inl) ++
                [.chain (.reveal (Sum.inr i) (seeds i))])))

/-- A request with its log entry keeps the step, from the facts of its answer. -/
theorem StepKept.of_request {r : RightStart} {seeds : SeedTable} {left : RightState}
    {right : JointState} {middle : ActionTrace GlobalChainValueIndex}
    {joint : ActionTrace JointIndex} (haligned : Aligned r seeds left right middle joint)
    (q : RequestA) (reply : Option AnswerA) {sa : RightState} {sc : JointState}
    {ta : ActionTrace GlobalChainValueIndex} {tc : ActionTrace JointIndex}
    (hcache : CacheAligned (r.withSeeds seeds).key r.key.publicParam (some r.commitmentWords) sa
      sc)
    (hcase : (sc.opened = right.opened ∧
        tc = ta.map (LeanXmssStaged.ObservedAction.reindex Sum.inl)) ∨
      ∃ i, Discloses seeds q reply i ∧
        sc.opened = Function.update right.opened i (some (seeds i)) ∧
        tc = ta.map (LeanXmssStaged.ObservedAction.reindex Sum.inl) ++
          [.chain (.reveal (Sum.inr i) (seeds i))]) :
    StepKept r seeds right [Event.request q reply]
      { sa with log := left.log ++ [⟨q, reply⟩] }
      { sc with right := { sc.right with log := right.right.log ++ [⟨q, reply⟩] } }
      (middle ++ ta) (joint ++ tc) := by
  have hcache' : CacheAligned (r.withSeeds seeds).key r.key.publicParam (some r.commitmentWords)
      { sa with log := left.log ++ [⟨q, reply⟩] }
      { sc with right := { sc.right with log := right.right.log ++ [⟨q, reply⟩] } } :=
    ⟨hcache.1, hcache.2.1, congrArg (· ++ [⟨q, reply⟩]) haligned.cache.2.2.1, hcache.2.2.2⟩
  have hnohash : ∀ x output i, Event.hash x output ∈ [Event.request q reply] →
      NamesTrueSeed seeds x i → right.opened i ≠ none :=
    fun x output i hmem => absurd hmem (by simp)
  rcases hcase with ⟨hopened, rfl⟩ | ⟨i, hdisc, hopened, rfl⟩
  · refine ⟨⟨hcache', fun j v hv => haligned.opened j v (by rw [← hopened]; exact hv), ?_, ?_,
      haligned.embeds.append (embeds_map_inl ta)⟩,
      fun j hj => Or.inl (by rw [← hopened]; exact hj), hnohash⟩
    · intro j hj v hmem
      rcases List.mem_append.1 hmem with hmem | hmem
      · exact haligned.unrevealed j (by rw [← hopened]; exact hj) v hmem
      · exact reveal_inr_not_mem_map_inl ta j v hmem
    · intro e he
      obtain ⟨m, hm⟩ := haligned.logged e (by rw [← hopened]; exact he)
      exact ⟨m, List.mem_append_left _ hm⟩
  · have hupd : ∀ j, j ≠ i → sc.opened j = right.opened j := fun j hj => by
      rw [hopened, Function.update_of_ne hj]
    have hself : sc.opened i = some (seeds i) := by rw [hopened, Function.update_self]
    refine ⟨⟨hcache', ?_, ?_, ?_, ?_⟩, ?_, hnohash⟩
    · intro j v hv
      by_cases hj : j = i
      · subst hj
        exact (Option.some.inj (hself.symm.trans hv)).symm
      · exact haligned.opened j v (by rw [← hupd j hj]; exact hv)
    · intro j hj v hmem
      have hji : j ≠ i := fun h => by
        subst h
        exact absurd (hself.symm.trans hj) (by simp)
      rcases List.mem_append.1 hmem with hmem | hmem
      · exact haligned.unrevealed j (by rw [← hupd j hji]; exact hj) v hmem
      · rcases List.mem_append.1 hmem with hmem | hmem
        · exact reveal_inr_not_mem_map_inl ta j v hmem
        · simp only [List.mem_singleton] at hmem
          injection hmem with hmem
          injection hmem with hindex
          exact hji (Sum.inr.inj hindex)
    · intro e he
      by_cases hei : seedIndex .bottom e = i
      · rcases hdisc with ⟨e', m, rfl, hi, rfl⟩ | ⟨b, data, rfl, hi, rfl⟩
        · have he' : e = e' := UInt32.toFin_inj.1 (congrArg Prod.snd (hei.trans hi))
          subst he'
          refine ⟨m, List.mem_append_right _ (List.mem_singleton.2 ?_)⟩
          rw [← hei]
          rfl
        · exact absurd (congrArg Prod.fst (hei.trans hi)) (by simp [seedIndex, Layer.isTop])
      · obtain ⟨m, hm⟩ := haligned.logged e (by rw [← hupd _ hei]; exact he)
        exact ⟨m, List.mem_append_left _ hm⟩
    · rw [← List.append_assoc]
      exact embeds_append_reveal (haligned.embeds.append (embeds_map_inl ta)) i (seeds i)
    · intro j hj
      by_cases hji : j = i
      · subst hji
        refine Or.inr ?_
        rcases hdisc with ⟨e, m, rfl, hi, rfl⟩ | ⟨b, data, rfl, hi, rfl⟩
        · exact .inl ⟨e, hi, m, _, List.mem_singleton.2 rfl⟩
        · exact .inr ⟨b, hi.trans (congrArg (seedIndex .top) (ofNat_val_topIndex b).symm), data,
            List.mem_singleton.2 rfl⟩
      · exact Or.inl (by rw [← hupd j hji]; exact hj)

/-- A request of the joint program is `jointAnswer`, with the log appended. -/
theorem jointImpl_request (r : RightStart) (table : JointIndex → Digest) (q : RequestA)
    (right : JointState) :
    (simulateQ (eagerTraceImpl table) ((jointImpl r (.inr q)).run right)).run =
      (fun z => ((z.1.1, ({ z.1.2 with right := { z.1.2.right with
        log := right.right.log ++ [⟨q, z.1.1⟩] } } : JointState)), z.2)) <$>
        (simulateQ (eagerTraceImpl table) (jointAnswer r right q)).run := by
  rw [jointImpl.eq_2, StateT.run, simulateQ_map, WriterT.run_map]

/-- The step contract of a request, from the step theorem of its answer on the caches. -/
theorem stepCouples_of_answerCouples {r : RightStart} {seeds : SeedTable}
    {chain : GlobalChainValueIndex → Digest} {q : RequestA}
    (h : AnswerCouples r seeds chain q) : StepCouples r seeds chain (.inr q) := by
  intro left right middle joint haligned
  rw [rightImpl_request, jointImpl_request]
  refine relTriple_map (relTriple_post_mono
    (h left right joint haligned.cache haligned.opened haligned.unrevealed) ?_)
  rintro ⟨⟨ua, sa⟩, ta⟩ ⟨⟨uc, sc⟩, tc⟩ hpost
  rcases hpost with hhit | ⟨hreply, hcache, hcase⟩
  · exact Or.inl hhit
  · dsimp only at hreply hcache hcase
    subst hreply
    exact Or.inr ⟨rfl, StepKept.of_request haligned q ua hcache hcase⟩

end LeanXmssStaged.CappedChain
