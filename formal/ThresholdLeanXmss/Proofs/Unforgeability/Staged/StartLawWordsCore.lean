module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.StartLawMarkedSource

/-!
# Proofs: the full words at the top bases

Key generation asks for the top base of each top key once, at its root.
So the full answer at each top base input is a fresh uniform word.
The run keeps these words, and its cache without them has the law of the model with these words.
The proof keeps the full word in the separation of `topBaseSeparation`.
The requests are fresh per top key, so one uniform word per key answers them.
-/

@[expose] public section

set_option autoImplicit false

open OracleSpec hiding romImpl
open OracleComp

namespace LeanXmssStaged.CappedChain

open XmssSecurity (Bridge.TableReq Bridge.TopRndPos Bridge.keygenTable Bridge.liftHash
    Bridge.signTable Bridge.tableRun_keygenTable Bridge.topSignFrom_lift Bridge.topTreeNode_lift
    Bridge.treeNode_lift ChainIndex Concrete.honestKeygen Concrete.sequenceFin Digest Encoding
    HashOutput HashSpec LeafIndex OracleWorld PublicParameter Randomness TopIndex romImpl
    truncateHash)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability
open DeterministicSigning (Resolves)

/-! ## Requests with fresh keys -/

section FreshKeys

variable {ι : Type} {base : OracleSpec ι} {Request Answer Key : Type}

/-- Every request has a new key, on every branch of the computation. -/
inductive FreshKeys (keyOf : Request → Key) {α : Type} :
    Set Key → OracleComp (base + (Request →ₒ Answer)) α → Prop
  | pure {used : Set Key} (value : α) : FreshKeys keyOf used (pure value)
  | base {used : Set Key} (input : base.Domain)
      (next : base.Range input → OracleComp (base + (Request →ₒ Answer)) α)
      (tail : ∀ answer, FreshKeys keyOf used (next answer)) :
      FreshKeys keyOf used (liftM ((base + (Request →ₒ Answer)).query (.inl input)) >>= next)
  | request {used : Set Key} (input : Request) (hnew : keyOf input ∉ used)
      (next : Answer → OracleComp (base + (Request →ₒ Answer)) α)
      (tail : ∀ answer, FreshKeys keyOf (insert (keyOf input) used) (next answer)) :
      FreshKeys keyOf used (liftM ((base + (Request →ₒ Answer)).query (.inr input)) >>= next)

variable {State Tape : Type} [DecidableEq Key]

/-- The run that answers each request with the tape of its key. -/
noncomputable def keyTableRun {α : Type} (keyOf : Request → Key)
    (handler : QueryImpl base (StateT State ProbComp))
    (sign : Request → Tape → StateT State ProbComp Answer) (table : Key → Tape)
    (computation : OracleComp (base + (Request →ₒ Answer)) α) : StateT State ProbComp α :=
  simulateQ (handler + fun request => sign request (table (keyOf request))) computation

theorem FreshKeys.keyTableRun_update {α : Type} {keyOf : Request → Key} {used : Set Key}
    {computation : OracleComp (base + (Request →ₒ Answer)) α}
    (h : FreshKeys keyOf used computation)
    (handler : QueryImpl base (StateT State ProbComp))
    (sign : Request → Tape → StateT State ProbComp Answer) (table : Key → Tape)
    (k : Key) (tape : Tape) (hused : k ∈ used) :
    keyTableRun keyOf handler sign (Function.update table k tape) computation =
      keyTableRun keyOf handler sign table computation := by
  induction h with
  | pure value => rfl
  | base input next _ ih =>
      change (handler input >>= fun answer =>
          keyTableRun keyOf handler sign (Function.update table k tape) (next answer)) =
        (handler input >>= fun answer => keyTableRun keyOf handler sign table (next answer))
      exact congrArg (fun f : base.Range input → StateT State ProbComp α => handler input >>= f)
        (funext fun answer => ih answer hused)
  | request input hnew next _ ih =>
      have hne : keyOf input ≠ k := fun heq => hnew (heq ▸ hused)
      change (sign input (Function.update table k tape (keyOf input)) >>= fun answer =>
          keyTableRun keyOf handler sign (Function.update table k tape) (next answer)) =
        (sign input (table (keyOf input)) >>= fun answer =>
          keyTableRun keyOf handler sign table (next answer))
      rw [Function.update_of_ne hne]
      exact congrArg
        (fun f : Answer → StateT State ProbComp α => sign input (table (keyOf input)) >>= f)
        (funext fun answer => ih answer (Set.mem_insert_of_mem _ hused))

variable [Finite Key] [Finite Tape] [Nonempty Tape] [SampleableType Tape]
  [SampleableType (Key → Tape)]

/-- A uniform table of keys answers fresh keys as fresh tapes. -/
theorem FreshKeys.evalDist_keyTableRun {α : Type} {keyOf : Request → Key} {used : Set Key}
    {computation : OracleComp (base + (Request →ₒ Answer)) α}
    (h : FreshKeys keyOf used computation)
    (handler : QueryImpl base (StateT State ProbComp))
    (sign : Request → Tape → StateT State ProbComp Answer) (state : State) :
    (do
      let table ← $ᵗ (Key → Tape)
      (keyTableRun keyOf handler sign table computation).run state) =ᵈ
      ((simulateQ (handler + fun request => do
        let tape ← liftM ($ᵗ Tape : ProbComp Tape)
        sign request tape) computation).run state) := by
  induction h generalizing state with
  | pure value =>
      simp only [keyTableRun, simulateQ_pure, StateT.run_pure]
      exact OracleComp.EvalDistEq.bind_const _ _
  | base input next _ ih =>
      simp only [keyTableRun, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      change (do
        let table ← $ᵗ (Key → Tape)
        let result ← (handler input).run state
        (keyTableRun keyOf handler sign table (next result.1)).run result.2) =ᵈ
          (do
            let result ← (handler input).run state
            (simulateQ (handler + fun request => do
              let tape ← liftM ($ᵗ Tape : ProbComp Tape)
              sign request tape) (next result.1)).run result.2)
      refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
      exact EvalDistEq.bind_right _ fun result => ih result.1 result.2
  | request input hnew next htail ih =>
      refine (evalDistEq_uniformSample_bind_update (keyOf input) _).symm.trans ?_
      simp only [keyTableRun, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      change (do
        let tape ← $ᵗ Tape
        let table ← $ᵗ (Key → Tape)
        let result ← (sign input (Function.update table (keyOf input) tape (keyOf input))).run state
        (keyTableRun keyOf handler sign (Function.update table (keyOf input) tape)
          (next result.1)).run result.2) =ᵈ
          (do
            let result ← ((do
              let tape ← liftM ($ᵗ Tape : ProbComp Tape)
              sign input tape) : StateT State ProbComp Answer).run state
            (simulateQ (handler + fun request => do
              let tape ← liftM ($ᵗ Tape : ProbComp Tape)
              sign request tape) (next result.1)).run result.2)
      simp only [Function.update_self, StateT.run_bind, StateT.run_liftM, bind_assoc, pure_bind]
      refine EvalDistEq.bind_right _ fun tape => ?_
      refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
      refine EvalDistEq.bind_right _ fun result => ?_
      have hsame : ∀ table : Key → Tape,
          keyTableRun keyOf handler sign (Function.update table (keyOf input) tape)
            (next result.1) =
            keyTableRun keyOf handler sign table (next result.1) := fun table =>
        (htail result.1).keyTableRun_update handler sign table (keyOf input) tape
          (Set.mem_insert _ _)
      simp_rw [hsame]
      exact ih result.1 result.2

end FreshKeys

/-! ## Key generation asks once per top key -/

theorem freshKeys_liftHash_bind {Request Answer Key α β : Type} (keyOf : Request → Key)
    (used : Set Key) (c : OracleComp HashSpec α)
    (k : α → OracleComp (OracleWorld + (Request →ₒ Answer)) β)
    (hk : ∀ a, FreshKeys keyOf used (k a)) :
    FreshKeys keyOf used (simulateQ (Bridge.liftHash (Request →ₒ Answer)) c >>= k) := by
  induction c using OracleComp.inductionOn with
  | pure a => simpa only [simulateQ_pure, pure_bind] using hk a
  | query_bind x next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, bind_assoc]
      exact FreshKeys.base (.inr x) _ fun a => ih a

theorem freshKeys_steps {Request Answer Key R γ β : Type} {n : Nat} (keyOf : Request → Key)
    (req : Fin n → R → Request) (hreq : ∀ i j r r', keyOf (req i r) = keyOf (req j r') → i = j)
    (g : Fin n → OracleComp HashSpec R) (h : Fin n → R → Answer → OracleComp HashSpec γ)
    (k : (Fin n → γ) → OracleComp (OracleWorld + (Request →ₒ Answer)) β)
    (hk : ∀ v used', FreshKeys keyOf used' (k v)) (used : Set Key)
    (hused : ∀ i r, keyOf (req i r) ∉ used) :
    FreshKeys keyOf used (Concrete.sequenceFin (fun i =>
      simulateQ (Bridge.liftHash _) (g i) >>= fun r =>
      liftM ((OracleWorld + (Request →ₒ Answer)).query (.inr (req i r))) >>= fun x =>
        simulateQ (Bridge.liftHash _) (h i r x)) >>= k) := by
  induction n generalizing used with
  | zero =>
      simp only [Concrete.sequenceFin, pure_bind]
      exact hk _ _
  | succ n ih =>
      simp only [Concrete.sequenceFin, bind_assoc]
      refine freshKeys_liftHash_bind _ _ _ _ fun r => ?_
      refine FreshKeys.request _ (hused 0 r) _ fun x => ?_
      refine freshKeys_liftHash_bind _ _ _ _ fun y => ?_
      have := ih (fun i => req i.succ)
        (fun i j r r' heq => Fin.succ_injective _ (hreq _ _ _ _ heq))
        (fun i => g i.succ) (fun i => h i.succ) (fun tail => k (Fin.cases y tail))
        (fun v used' => hk _ _) (insert (keyOf (req 0 r)) used) (fun i r' hmem => by
          rcases Set.mem_insert_iff.mp hmem with heq | hmem
          · exact Fin.succ_ne_zero i (hreq _ _ _ _ heq)
          · exact hused _ _ hmem)
      simpa only [bind_assoc, pure_bind] using this

/-- Key generation with requests asks for each top key once. -/
theorem freshKeys_keygenTable (P : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (topSecret : TopIndex → ChainIndex → Digest) :
    FreshKeys (Prod.fst : Bridge.TopRndPos → TopIndex) ∅
      (Bridge.keygenTable P secret topSecret) := by
  unfold Bridge.keygenTable Concrete.honestKeygen
  simp only [Bridge.treeNode_lift, Bridge.topTreeNode_lift, Bridge.topSignFrom_lift]
  exact freshKeys_steps Prod.fst (fun key root => (key, root)) (fun i j r r' h => h) _ _ _
    (fun v used' => freshKeys_liftHash_bind _ _ _ _ fun _ => .pure _) ∅ (fun _ _ h => h)

/-! ## The full words at the top bases -/

/-- A top base request answered by a full word. The word goes into the cache at its input. -/
noncomputable def writeWord (key : IdealKey) (pos : Bridge.TopRndPos) (word : HashOutput) :
    StateT (QueryCache HashSpec) ProbComp Randomness :=
  StateT.mk fun c => pure (truncateHash word, c.cacheQuery (topBaseInput key pos) word)

/-- Hashed top bases at fresh keys are fresh words in the cache. -/
theorem evalDist_baseImpl_writeWord (key : IdealKey) {α : Type}
    (comp : OracleComp (OracleWorld + Bridge.TableReq) α) (used : Set TopIndex)
    (hfresh : FreshKeys (Prod.fst : Bridge.TopRndPos → TopIndex) used comp)
    (havoid : comp.IsQueryBoundP (BaseOrUnif key) 0) (c : QueryCache HashSpec)
    (hc : ∀ pos : Bridge.TopRndPos, pos.1 ∉ used → c (topBaseInput key pos) = none) :
    ((simulateQ (romImpl + baseImpl key) comp).run c) =ᵈ
      ((simulateQ (romImpl + fun pos => do
        let word ← liftM ($ᵗ HashOutput : ProbComp HashOutput)
        writeWord key pos word) comp).run c) := by
  induction hfresh generalizing c with
  | pure value => exact .of_eq rfl
  | base input next _ ih =>
      rw [isQueryBoundP_query_bind_iff] at havoid
      obtain ⟨h1, h2⟩ := havoid
      cases input with
      | inl n => exact absurd h1 (by simp [BaseOrUnif])
      | inr x =>
        have hx : ¬ TopBaseInput key x := by simpa [BaseOrUnif] using h1
        have htail : ∀ u, (next u).IsQueryBoundP (BaseOrUnif key) 0 := fun u => by
          simpa [BaseOrUnif, hx] using h2 u
        simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
        change (((randomOracle x : StateT _ ProbComp _).run c) >>= _) =ᵈ
          (((randomOracle x : StateT _ ProbComp _).run c) >>= _)
        refine OracleComp.EvalDistEq.bind_congr_of_support _ fun u hu => ?_
        have hu2 : u.2 = c.cacheQuery x u.1 :=
          QueryImpl.withCaching_run_eq_cacheQuery uniformSampleImpl (t := x) (z := u) hu
        refine ih u.1 (htail u.1) u.2 fun pos hpos => ?_
        rw [hu2, QueryCache.cacheQuery_of_ne _ _ fun h : topBaseInput key pos = x =>
          hx ⟨pos.1, pos.2, h.symm⟩]
        exact hc pos hpos
  | request pos hnew next _ ih =>
      rw [isQueryBoundP_query_bind_iff] at havoid
      have htail : ∀ u, (next u).IsQueryBoundP (BaseOrUnif key) 0 := fun u => by
        simpa [BaseOrUnif] using havoid.2 u
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      change (((baseImpl key pos).run c) >>= _) =ᵈ (((do
        let word ← liftM ($ᵗ HashOutput : ProbComp HashOutput)
        writeWord key pos word) : StateT (QueryCache HashSpec) ProbComp Randomness).run c >>= _)
      have hnone : c (topBaseInput key pos) = none := hc pos hnew
      have hrun : (baseImpl key pos).run c = (fun o => (toRandomness (Xmss.halfOf 0
          (HashSig.ofOutputLanes o)), c.cacheQuery (topBaseInput key pos) o)) <$>
          (uniformSampleImpl (spec := HashSpec) (topBaseInput key pos) : ProbComp HashOutput) := by
        unfold baseImpl
        rw [show baseQuery key pos.1 pos.2 = (fun o => toRandomness (Xmss.halfOf 0
            (HashSig.ofOutputLanes o))) <$>
            (liftM (HashSpec.query (topBaseInput key pos)) : OracleComp HashSpec HashOutput)
            from rfl,
          simulateQ_map, simulateQ_spec_query, StateT.run_map,
          QueryImpl.withCaching_run_none _ hnone,
          Functor.map_map]
      rw [hrun]
      simp only [writeWord, StateT.run_bind, StateT.run_liftM, StateT.run_mk,
        map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
      refine OracleComp.EvalDistEq.bind_congr_of_support _ fun o _ => ?_
      rw [show toRandomness (Xmss.halfOf 0 (HashSig.ofOutputLanes o)) = truncateHash o from
        (congrArg toRandomness (halfOf_mod_two_ofOutput o 0)).trans (toRandomness_ofRandomizer _)]
      refine ih _ (htail _) _ fun pos' hpos' => ?_
      rw [Set.mem_insert_iff, not_or] at hpos'
      rw [QueryCache.cacheQuery_of_ne _ _ fun h =>
        hpos'.1 (congrArg Prod.fst (topBaseInput_injective key h))]
      exact hc pos' hpos'.2

/-- The written words leave the run that reads them. -/
theorem keyTableRun_writeWord_erase (key : IdealKey) (words : TopIndex → HashOutput) {α : Type}
    (comp : OracleComp (OracleWorld + Bridge.TableReq) α)
    (havoid : comp.IsQueryBoundP (BaseOrUnif key) 0) (c : QueryCache HashSpec) :
    (fun r => (r.1, eraseTopBases key r.2)) <$>
        (keyTableRun Prod.fst romImpl (writeWord key) words comp).run c =
      (DeterministicSigning.tableRun romImpl Bridge.signTable (fun pos => words pos.1) comp).run
        (eraseTopBases key c) := by
  induction comp using OracleComp.inductionOn generalizing c with
  | pure a => simp [keyTableRun, DeterministicSigning.tableRun]
  | query_bind input next ih =>
      rw [isQueryBoundP_query_bind_iff] at havoid
      obtain ⟨h1, h2⟩ := havoid
      rcases input with (n | x) | pos
      · exact absurd h1 (by simp [BaseOrUnif])
      · have hx : ¬ TopBaseInput key x := by simpa [BaseOrUnif] using h1
        have htail : ∀ u, (next u).IsQueryBoundP (BaseOrUnif key) 0 := fun u => by
          simpa [BaseOrUnif, hx] using h2 u
        have herase : eraseTopBases key c x = c x := by simp [eraseTopBases, hx]
        simp only [keyTableRun, DeterministicSigning.tableRun, simulateQ_bind, simulateQ_spec_query,
          StateT.run_bind, map_bind]
        change (((randomOracle x : StateT _ ProbComp _).run c) >>= _) =
          (((randomOracle x : StateT _ ProbComp _).run (eraseTopBases key c)) >>= _)
        cases hcx : c x with
        | some a =>
          rw [QueryImpl.withCaching_run_some _ hcx,
            QueryImpl.withCaching_run_some _ (herase.trans hcx), pure_bind, pure_bind]
          exact ih a (htail a) c
        | none =>
          rw [QueryImpl.withCaching_run_none _ hcx,
            QueryImpl.withCaching_run_none _ (herase.trans hcx)]
          simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
          refine bind_congr fun a => ?_
          rw [← map_eq_bind_pure_comp, ← eraseTopBases_cacheQuery_of_not_mem hx]
          exact ih a (htail a) _
      · have htail : ∀ u, (next u).IsQueryBoundP (BaseOrUnif key) 0 := fun u => by
          simpa [BaseOrUnif] using h2 u
        simp only [keyTableRun, DeterministicSigning.tableRun, simulateQ_bind, simulateQ_spec_query,
          StateT.run_bind, map_bind]
        change ((writeWord key pos (words pos.1)).run c >>= _) =
          ((Bridge.signTable pos (words pos.1)).run (eraseTopBases key c) >>= _)
        simp only [writeWord, Bridge.signTable, StateT.run_mk, pure_bind]
        rw [← eraseTopBases_cacheQuery_of_mem ⟨pos.1, pos.2, rfl⟩ c (words pos.1)]
        exact ih _ (htail _) _

/-- A run with written words has the word of the table at each top base input in its cache. -/
theorem keyTableRun_writeWord_words (key : IdealKey) (words : TopIndex → HashOutput) {α : Type}
    (comp : OracleComp (OracleWorld + Bridge.TableReq) α)
    (havoid : comp.IsQueryBoundP (BaseOrUnif key) 0) (c : QueryCache HashSpec)
    (hc : ∀ (pos : Bridge.TopRndPos) o, c (topBaseInput key pos) = some o → o = words pos.1) :
    ∀ r ∈ support ((keyTableRun Prod.fst romImpl (writeWord key) words comp).run c),
      ∀ (pos : Bridge.TopRndPos) o, r.2 (topBaseInput key pos) = some o → o = words pos.1 := by
  induction comp using OracleComp.inductionOn generalizing c with
  | pure a =>
      intro r hr
      simp only [keyTableRun, simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hr
      subst hr
      exact hc
  | query_bind input next ih =>
      rw [isQueryBoundP_query_bind_iff] at havoid
      obtain ⟨h1, h2⟩ := havoid
      intro r hr
      rw [keyTableRun, simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at hr
      obtain ⟨⟨a, c'⟩, hu, hr⟩ := (mem_support_bind_iff _ _ _).1 hr
      rcases input with (n | x) | pos
      · exact absurd h1 (by simp [BaseOrUnif])
      · have hx : ¬ TopBaseInput key x := by simpa [BaseOrUnif] using h1
        change (a, c') ∈ support ((randomOracle x : StateT _ ProbComp _).run c) at hu
        have hu2 : c' = c.cacheQuery x a :=
          QueryImpl.withCaching_run_eq_cacheQuery uniformSampleImpl (t := x) (z := (a, c')) hu
        refine ih a (by simpa [BaseOrUnif, hx] using h2 a) c' (fun pos o ho => ?_) r hr
        rw [hu2, QueryCache.cacheQuery_of_ne _ _ fun h : topBaseInput key pos = x =>
          hx ⟨pos.1, pos.2, h.symm⟩] at ho
        exact hc pos o ho
      · change (a, c') ∈ support ((writeWord key pos (words pos.1)).run c) at hu
        simp only [writeWord, StateT.run_mk, support_pure, Set.mem_singleton_iff] at hu
        obtain ⟨rfl, rfl⟩ := hu
        refine ih _ (by simpa [BaseOrUnif] using h2 _) _ (fun pos' o ho => ?_) r hr
        by_cases hp : topBaseInput key pos' = topBaseInput key pos
        · rw [hp, QueryCache.cacheQuery_self] at ho
          cases ho
          rw [topBaseInput_injective key hp]
        · rw [QueryCache.cacheQuery_of_ne _ _ hp] at ho
          exact hc pos' o ho

/-- A full word of a cache at some top base input of key `b`. -/
noncomputable def rowWord (key : IdealKey) (c : QueryCache HashSpec) (b : TopIndex) : HashOutput :=
  (c (Classical.epsilon fun y => (∃ root, y = topBaseInput key (b, root)) ∧ c y ≠ none)).getD 0

/-- The full word of a cache at the top base input of key `b` at its replayed root. -/
noncomputable def topWordOf (key : IdealKey) (c : QueryCache HashSpec) (b : TopIndex) :
    HashOutput :=
  (c (topBaseInput key (b, replayRoot key c b))).getD (rowWord key c b)

/-- A cache with one word per top key, and a word for each key, reads that word. -/
theorem topWordOf_eq (key : IdealKey) (c : QueryCache HashSpec) (words : TopIndex → HashOutput)
    (hwords : ∀ (pos : Bridge.TopRndPos) o, c (topBaseInput key pos) = some o → o = words pos.1)
    (hrow : ∀ b, ∃ root, c (topBaseInput key (b, root)) ≠ none) : topWordOf key c = words := by
  funext b
  unfold topWordOf
  cases h : c (topBaseInput key (b, replayRoot key c b)) with
  | some o => exact hwords _ o h
  | none =>
      obtain ⟨root, hroot⟩ := hrow b
      obtain ⟨⟨root', hy⟩, hne⟩ := Classical.epsilon_spec
        (p := fun y => (∃ root, y = topBaseInput key (b, root)) ∧ c y ≠ none)
        ⟨topBaseInput key (b, root), ⟨root, rfl⟩, hroot⟩
      obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.mp hne
      unfold rowWord
      rw [Option.getD_none, ho, Option.getD_some]
      rw [hy] at ho
      exact hwords _ o ho

/-- The model key generation with hashed top bases is a uniform table of top words, then a run
that writes them. -/
theorem queriedKeygen_run_words (key : IdealKey) :
    (simulateQ randomOracle (queriedKeygen key)).run ∅ =ᵈ (do
      let words ← $ᵗ (TopIndex → HashOutput)
      (keyTableRun Prod.fst romImpl (writeWord key) words (Bridge.keygenTable (idealParameter key)
        (idealSecret key) (idealTopSecret key))).run ∅) := by
  have hfresh := freshKeys_keygenTable (idealParameter key) (idealSecret key) (idealTopSecret key)
  rw [queriedKeygen_run_eq]
  exact (evalDist_baseImpl_writeWord key _ ∅ hfresh
    (keygenTable_queryBound key (idealSecret key) (idealTopSecret key)) ∅ fun _ _ => rfl).trans
    (hfresh.evalDist_keyTableRun romImpl (writeWord key) ∅).symm

-- The computation stays a variable here, so the kernel does not reduce it.
/-- A result of a run of a hash computation from the empty cache resolves it. -/
theorem resolves_of_mem_run {α : Type} (comp : OracleComp HashSpec α)
    (R : α × QueryCache HashSpec) (hR : R ∈ support ((simulateQ randomOracle comp).run ∅)) :
    Resolves R.2 comp R.1 :=
  DeterministicSigning.resolves_of_run comp ∅ R hR

/-- Each run with written words has a word at some top base input of each top key. -/
theorem keyTableRun_writeWord_row (key : IdealKey) (words : TopIndex → HashOutput) :
    ∀ R ∈ support ((keyTableRun Prod.fst romImpl (writeWord key) words
      (Bridge.keygenTable (idealParameter key) (idealSecret key) (idealTopSecret key))).run ∅),
      ∀ b, ∃ root, R.2 (topBaseInput key (b, root)) ≠ none := by
  intro R hR b
  have hR' : R ∈ support ((simulateQ randomOracle (queriedKeygen key)).run ∅) := by
    rw [OracleComp.support_eq_of_evalDistEq (queriedKeygen_run_words key), mem_support_bind_iff]
    exact ⟨words, by simp only [support_uniformSample, Set.mem_univ], hR⟩
  exact ⟨replayRoot key R.2 b, topBase_of_resolves (resolves_of_mem_run _ R hR') b⟩

/-- A run with written words, without them, is the model key generation with the words. -/
theorem keyTableRun_writeWord_eraseResult (key : IdealKey) (words : TopIndex → HashOutput) :
    (fun R => (eraseResult key R, words)) <$> (keyTableRun Prod.fst romImpl (writeWord key) words
      (Bridge.keygenTable (idealParameter key) (idealSecret key) (idealTopSecret key))).run ∅ =
      ((simulateQ randomOracle (idealWordKeygen key words)).run ∅ >>= fun run => pure
          (run, words)) := by
  have herase := keyTableRun_writeWord_erase key words _
    (keygenTable_queryBound key (idealSecret key) (idealTopSecret key)) ∅
  rw [eraseTopBases_empty, Bridge.tableRun_keygenTable] at herase
  have hbase : (fun (b : TopIndex) (_ : Digest) =>
      (pure (topBaseOfWords words b) : OracleComp HashSpec Randomness)) =
      fun b root =>
        pure (truncateHash ((fun pos : Bridge.TopRndPos => words pos.1) (b, root))) := by
    funext b root
    exact congrArg pure ((congrArg toRandomness (halfOf_mod_two_ofOutput (words b) 0)).trans
      (toRandomness_ofRandomizer _))
  have hcomp : ∀ X : ProbComp ((Digest × (TopIndex → Option (Randomness × Encoding))) ×
      QueryCache HashSpec), (fun R => (eraseResult key R, words)) <$> X =
      (fun r => (r, words)) <$> ((fun r => (r.1, eraseTopBases key r.2)) <$> X) := fun X => by
    rw [Functor.map_map]
    rfl
  rw [hcomp, herase, idealWordKeygen, hbase, map_eq_bind_pure_comp]
  rfl

/-- The run of the model key generation with hashed top bases keeps uniform full words.
Without them, its cache has the law of the model with these words. -/
theorem topWordsLaw (key : IdealKey) :
    ((fun R => (eraseResult key R, topWordOf key R.2)) <$>
        (simulateQ randomOracle (queriedKeygen key)).run ∅) =ᵈ
      (do
        let topWords ← $ᵗ (TopIndex → HashOutput)
        let run ← (simulateQ randomOracle (idealWordKeygen key topWords)).run ∅
        pure (run, topWords)) := by
  refine ((queriedKeygen_run_words key).map _).trans ?_
  rw [map_bind]
  refine EvalDistEq.bind_right _ fun words => ?_
  refine (evalDist_map_congr_of_support _ _ (fun R => (eraseResult key R, words))
    fun R hR => ?_).trans (.of_eq (keyTableRun_writeWord_eraseResult key words))
  rw [topWordOf_eq key R.2 words (keyTableRun_writeWord_words key words _
    (keygenTable_queryBound key (idealSecret key) (idealTopSecret key)) ∅
    (fun _ _ h => by simp at h) R hR) (keyTableRun_writeWord_row key words R hR)]

end LeanXmssStaged.CappedChain
