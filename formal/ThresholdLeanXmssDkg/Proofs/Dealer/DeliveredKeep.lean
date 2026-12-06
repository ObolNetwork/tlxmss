module

public import ThresholdLeanXmssDkg.Proofs.Dealer.DeliveredRequest

/-!
# State agreement across dealer requests

Requests preserve the dealer, extend the log and fill empty cache entries with the settled
trees. These properties maintain the agreement with the forger.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {C : Committee} {E : Type}

/-- The operator state's cache agrees with the eager trees at every filled entry. -/
private def CacheInside (eager : Fin (2 ^ LAYER_HEIGHT) → Option Tsig.BottomTree)
    (trees : Fin (2 ^ LAYER_HEIGHT) → Option (Option Tsig.BottomTree)) : Prop :=
  ∀ b, trees b = none ∨ trees b = some (eager b)

/-- A build of a cached tree whose tree is settled is the settled tree, with the tree in the
cache. -/
private theorem run_bottomOnce_of_settled
    (hash : Tsig.Hash C (OracleComp (unifSpec + StreamWorld HashSpec C))) (st : Tsig.SignerState C)
    (b : Fin (2 ^ LAYER_HEIGHT)) (tree : Option Tsig.BottomTree) (w : World HashSpec C)
    (hcache : st.trees b = none ∨ st.trees b = some tree)
    (settled : Settled w (Tsig.bottomTree hash st.dealer.publicParam st.dealer.seeds st.dealer.top b)
      tree) :
    (simulateQ worldImpl (Tsig.bottomOnce hash st b)).run w =
      pure ((tree, { st with trees := Function.update st.trees b (some tree) }), w) := by
  rcases hcache with hmiss | hhit
  · simp only [Tsig.bottomOnce, hmiss, simulateQ_bind, simulateQ_pure, StateT.run_bind]
    rw [settled, pure_bind]
    rfl
  · have hupdate : Function.update st.trees b (some tree) = st.trees := by
      rw [← hhit, Function.update_eq_self]
    simp only [Tsig.bottomOnce, hhit, simulateQ_pure, StateT.run_pure, hupdate]

/-- The update of a cache inside the eager trees by an eager tree. -/
private theorem CacheInside.update {eager : Fin (2 ^ LAYER_HEIGHT) → Option Tsig.BottomTree}
    {trees : Fin (2 ^ LAYER_HEIGHT) → Option (Option Tsig.BottomTree)} (h : CacheInside eager trees)
    (b : Fin (2 ^ LAYER_HEIGHT)) :
    CacheInside eager (Function.update trees b (some (eager b))) := by
  intro b'
  by_cases hb : b' = b
  · subst hb
    exact Or.inr (by simp)
  · simpa [Function.update_of_ne hb] using h b'

/-- A state of each output of a computation in the image of a map. -/
private theorem state_of_mem_support_map {γ δ : Type} (oa : OracleComp (unifSpec + StreamWorld HashSpec C) γ)
    (f : γ → δ) (P : δ → Prop) (hf : ∀ c, P (f c)) (w : World HashSpec C)
    (z : δ × World HashSpec C) (hz : z ∈ support ((simulateQ worldImpl (f <$> oa)).run w)) :
    P z.1 := by
  rw [simulateQ_map, StateT.run_map, support_map] at hz
  obtain ⟨y, _, rfl⟩ := hz
  exact hf y.1

/-- Each output of a bind is an output of its continuation. -/
theorem out_of_mem_support_bind {γ δ : Type} (oa : OracleComp (unifSpec + StreamWorld HashSpec C) γ)
    (f : γ → OracleComp (unifSpec + StreamWorld HashSpec C) δ) (P : δ → Prop)
    (hf : ∀ c w' (z' : δ × World HashSpec C), z' ∈ support ((simulateQ worldImpl (f c)).run w') →
      P z'.1)
    (w : World HashSpec C) (z : δ × World HashSpec C)
    (hz : z ∈ support ((simulateQ worldImpl (oa >>= f)).run w)) : P z.1 := by
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨y, _, hy⟩ := hz
  exact hf y.1 y.2 z hy

/-- The output of a pure computation. -/
theorem out_of_mem_support_pure {δ : Type} (a : δ) (w : World HashSpec C) (z : δ × World HashSpec C)
    (hz : z ∈ support ((simulateQ worldImpl (pure a : OracleComp (unifSpec + StreamWorld HashSpec C)
      δ)).run w)) : z.1 = a := by
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  rw [hz]

/-- **The answers keep the dealer and the cache inside the eager trees**, when the eager trees are
settled. -/
private theorem answer_keeps (hash : Tsig.Hash C (OracleComp (unifSpec + StreamWorld HashSpec C)))
    (st : Tsig.SignerState C) (eager : Fin (2 ^ LAYER_HEIGHT) → Option Tsig.BottomTree)
    (w : World HashSpec C) (hcache : CacheInside eager st.trees)
    (settled : ∀ b, Settled w (Tsig.bottomTree hash st.dealer.publicParam st.dealer.seeds
      st.dealer.top b) (eager b))
    (r : Tsig.Request C) (z : (Tsig.OperatorSpec C r × Tsig.SignerState C) × World HashSpec C)
    (hz : z ∈ support ((simulateQ worldImpl (Tsig.answer hash st r)).run w)) :
    z.1.2.dealer = st.dealer ∧ CacheInside eager z.1.2.trees := by
  cases r with
  | corrupt i =>
    simp only [Tsig.answer] at hz
    split_ifs at hz <;> simp at hz <;> subst hz <;> exact ⟨rfl, hcache⟩
  | round1 i J leafIndex message =>
    simp only [Tsig.answer] at hz
    split_ifs at hz
    · simp at hz
      subst hz
      exact ⟨rfl, hcache⟩
    · refine out_of_mem_support_bind _ _ (fun x => x.2.dealer = st.dealer ∧ CacheInside eager x.2.trees)
        (fun c w' z' hz' => ?_) w z hz
      rw [out_of_mem_support_pure _ w' z' hz']
      exact ⟨rfl, hcache⟩
  | tree b =>
    simp only [Tsig.answer] at hz
    rw [simulateQ_bind, StateT.run_bind, run_bottomOnce_of_settled hash st b (eager b) w (hcache b)
      (settled b), pure_bind] at hz
    have keep : CacheInside eager (Function.update st.trees b (some (eager b))) := hcache.update b
    revert hz keep
    cases eager b with
    | none =>
      intro hz keep
      rw [out_of_mem_support_pure _ w z hz]
      exact ⟨rfl, keep⟩
    | some t =>
      intro hz keep
      refine out_of_mem_support_bind _ _ (fun x => x.2.dealer = st.dealer ∧ CacheInside eager x.2.trees)
        (fun c w' z' hz' => ?_) w z hz
      rw [out_of_mem_support_pure _ w' z' hz']
      exact ⟨rfl, keep⟩
  | round2 i J leafIndex message parts =>
    simp only [Tsig.answer] at hz
    split_ifs at hz
    · rw [out_of_mem_support_pure _ w z hz]
      exact ⟨rfl, hcache⟩
    · rw [simulateQ_bind, StateT.run_bind, run_bottomOnce_of_settled hash st _ (eager _) w
        (hcache _) (settled _), pure_bind] at hz
      have keep : CacheInside eager (Function.update st.trees (Tsig.treeOf leafIndex)
          (some (eager (Tsig.treeOf leafIndex)))) := hcache.update _
      revert hz keep
      cases eager (Tsig.treeOf leafIndex) with
      | none =>
        intro hz keep
        rw [out_of_mem_support_pure _ w z hz]
        exact ⟨rfl, keep⟩
      | some t =>
        intro hz keep
        refine out_of_mem_support_bind _ _
          (fun x => x.2.dealer = st.dealer ∧ CacheInside eager x.2.trees)
          (fun c w' z' hz' => ?_) w z hz
        refine out_of_mem_support_bind _ _
          (fun x => x.2.dealer = st.dealer ∧ CacheInside eager x.2.trees)
          (fun c' w'' z'' hz'' => ?_) w' z' hz'
        rw [out_of_mem_support_pure _ w'' z'' hz'']
        exact ⟨rfl, keep⟩

/-- **The top answers keep the dealer and the cache inside the eager trees**, when the eager trees
are settled. -/
private theorem topAnswer_keeps (hash : Tsig.Hash C (OracleComp (unifSpec + StreamWorld HashSpec C)))
    (D : Coalition C) (top : GenTree) (st : Tsig.SignerState C)
    (eager : Fin (2 ^ LAYER_HEIGHT) → Option Tsig.BottomTree)
    (w : World HashSpec C) (hcache : CacheInside eager st.trees)
    (settled : ∀ b, Settled w (Tsig.bottomTree hash st.dealer.publicParam st.dealer.seeds
      st.dealer.top b) (eager b))
    (r : TopRequest C) (z : (TopSessionSpec C r × Tsig.SignerState C) × World HashSpec C)
    (hz : z ∈ support ((simulateQ worldImpl (topAnswer hash D top st r)).run w)) :
    z.1.2.dealer = st.dealer ∧ CacheInside eager z.1.2.trees := by
  rw [topAnswer_eq_topAnswerAfter] at hz
  have keep : CacheInside eager (Function.update st.trees (topRequestTree r)
      (some (eager (topRequestTree r)))) := hcache.update _
  cases r with
  | round1 i J b =>
    simp only [topAnswerAfter] at hz
    split_ifs at hz
    · rw [out_of_mem_support_pure _ w z hz]
      exact ⟨rfl, hcache⟩
    · rw [simulateQ_bind, StateT.run_bind, run_bottomOnce_of_settled hash st _ (eager _) w
        (hcache _) (settled _), pure_bind] at hz
      revert hz keep
      cases eager (topRequestTree (.round1 i J b)) with
      | none =>
        intro keep hz
        rw [out_of_mem_support_pure _ w z hz]
        exact ⟨rfl, keep⟩
      | some t =>
        intro keep hz
        refine out_of_mem_support_bind _ _
          (fun x => x.2.dealer = st.dealer ∧ CacheInside eager x.2.trees)
          (fun c w' z' hz' => ?_) w z hz
        rw [out_of_mem_support_pure _ w' z' hz']
        exact ⟨rfl, keep⟩
  | round2 i J b parts =>
    simp only [topAnswerAfter] at hz
    split_ifs at hz
    · rw [out_of_mem_support_pure _ w z hz]
      exact ⟨rfl, hcache⟩
    · rw [simulateQ_bind, StateT.run_bind, run_bottomOnce_of_settled hash st _ (eager _) w
        (hcache _) (settled _), pure_bind] at hz
      revert hz keep
      cases eager (topRequestTree (.round2 i J b parts)) with
      | none =>
        intro keep hz
        rw [out_of_mem_support_pure _ w z hz]
        exact ⟨rfl, keep⟩
      | some t =>
        intro keep hz
        refine out_of_mem_support_bind _ _
          (fun x => x.2.dealer = st.dealer ∧ CacheInside eager x.2.trees)
          (fun c w' z' hz' => ?_) w z hz
        rw [out_of_mem_support_pure _ w' z' hz']
        exact ⟨rfl, keep⟩

section Steps

variable (aes : Aes) (D : Coalition C) [Field E] [Algebra Bit E] (K : Constants C E)
  (circuits : RowCircuits) (settings : Settings) (ceremonies : ℕ)

/-- The agreement of the states holds in each larger world. -/
private theorem DealtSideAgrees.mono {σ : Type} {keys : C.Party → Option (Tsig.Keys C)}
    {trees : Fin (2 ^ LAYER_HEIGHT) → Option Tsig.BottomTree} {opened : Fin (2 ^ LAYER_HEIGHT) → Digest}
    {prefixL : QueryLog (Tsig.OperatorSpec C)} {s : CeremonyState C σ (DealerSide C)}
    {w w' : World HashSpec C} (h : DealtSideAgrees aes D keys trees opened prefixL s w) (hle : w ≤ w') :
    DealtSideAgrees aes D keys trees opened prefixL s w' :=
  ⟨h.pub, h.log, h.cache, fun b => (h.built b).mono hle, fun b => (h.opened b).mono hle⟩

/-- The agreement of the states gives the settled cache of the dealer that its test reads. -/
theorem DealtSideAgrees.treesSettled {σ : Type} {keys : C.Party → Option (Tsig.Keys C)}
    {trees : Fin (2 ^ LAYER_HEIGHT) → Option Tsig.BottomTree} {opened : Fin (2 ^ LAYER_HEIGHT) → Digest}
    {prefixL : QueryLog (Tsig.OperatorSpec C)} {s : CeremonyState C σ (DealerSide C)}
    {w : World HashSpec C} (h : DealtSideAgrees aes D keys trees opened prefixL s w) :
    DealerTreesSettled (hiddenHash (romHash C aes) D).toHash s.aux.1 w := by
  intro b tree ht
  rcases h.cache b with hmiss | hhit
  · rw [hmiss] at ht
    cases ht
  · rw [hhit] at ht
    cases ht
    exact h.built b

/-- **A request of the signing keeps the agreement of the states** and the held state. -/
private theorem dealerMainImpl_request_keeps (A : DkgForger HashSpec C E) (top : GenTree)
    (init : DealerSide C) (dealt seeds : C.Term → Seed) (keys : C.Party → Option (Tsig.Keys C))
    (trees : Fin (2 ^ LAYER_HEIGHT) → Option Tsig.BottomTree) (opened : Fin (2 ^ LAYER_HEIGHT) → Digest)
    (prefixL : QueryLog (Tsig.OperatorSpec C)) (r : Tsig.Request C)
    (s : CeremonyState C A.net.State (DealerSide C)) (w : World HashSpec C)
    (h : DealtSideAgrees aes D keys trees opened prefixL s w)
    (p : (Tsig.OperatorSpec C r × CeremonyState C A.net.State (DealerSide C)) × World HashSpec C)
    (hp : p ∈ support ((simulateQ worldImpl
      ((dealerMainImpl aes D K circuits settings ceremonies A top init dealt seeds keys
        (.inr (.inl (.inr (.inl r))))).run s)).run w)) :
    p.1.2.held = s.held ∧ DealtSideAgrees aes D keys trees opened prefixL p.1.2 p.2 := by
  have hle := run_support_le _ w p hp
  rw [dealerMainImpl_request_run, simulateQ_map, StateT.run_map, support_map] at hp
  obtain ⟨y, hy, rfl⟩ := hp
  refine ⟨rfl, ?_⟩
  simp only [dealerRequests, StateT.run_mk] at hy
  split_ifs at hy
  · rw [simulateQ_map, StateT.run_map, support_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have k := answer_keeps (hiddenHash (romHash C aes) D).toHash s.aux.1 trees w h.cache h.built r
      x hx
    have hle' := run_support_le _ w x hx
    refine ⟨h.pub, ?_, k.2, ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton]
      exact h.log.trans (Nat.le_succ _)
    · intro b
      rw [k.1]
      exact (h.built b).mono hle'
    · intro b
      rw [k.1]
      exact (h.opened b).mono hle'
  · have hy1 := out_of_mem_support_pure _ w y hy
    have hle' := run_support_le _ w y hy
    obtain ⟨⟨a, aux⟩, w'⟩ := y
    obtain rfl : aux = s.aux := congrArg Prod.snd hy1
    exact h.mono aes D hle'

/-- **A top request keeps the agreement of the states** and the held state. -/
private theorem dealerMainImpl_topRequest_keeps (A : DkgForger HashSpec C E) (top : GenTree)
    (init : DealerSide C) (dealt seeds : C.Term → Seed) (keys : C.Party → Option (Tsig.Keys C))
    (trees : Fin (2 ^ LAYER_HEIGHT) → Option Tsig.BottomTree) (opened : Fin (2 ^ LAYER_HEIGHT) → Digest)
    (prefixL : QueryLog (Tsig.OperatorSpec C)) (r : TopRequest C)
    (s : CeremonyState C A.net.State (DealerSide C)) (w : World HashSpec C)
    (h : DealtSideAgrees aes D keys trees opened prefixL s w)
    (p : (TopSessionSpec C r × CeremonyState C A.net.State (DealerSide C)) × World HashSpec C)
    (hp : p ∈ support ((simulateQ worldImpl
      ((dealerMainImpl aes D K circuits settings ceremonies A top init dealt seeds keys
        (.inr (.inl (.inr (.inr r))))).run s)).run w)) :
    p.1.2.held = s.held ∧ DealtSideAgrees aes D keys trees opened prefixL p.1.2 p.2 := by
  rw [dealerMainImpl_topRequest_run, simulateQ_map, StateT.run_map, support_map] at hp
  obtain ⟨y, hy, rfl⟩ := hp
  refine ⟨rfl, ?_⟩
  simp only [dealerRequests, StateT.run_mk] at hy
  split_ifs at hy
  · rw [simulateQ_map, StateT.run_map, support_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have k := topAnswer_keeps (hiddenHash (romHash C aes) D).toHash D top s.aux.1 trees w h.cache
      h.built r x hx
    have hle' := run_support_le _ w x hx
    refine ⟨h.pub, h.log, k.2, ?_, ?_⟩
    · intro b
      rw [k.1]
      exact (h.built b).mono hle'
    · intro b
      rw [k.1]
      exact (h.opened b).mono hle'
  · have hy1 := out_of_mem_support_pure _ w y hy
    have hle' := run_support_le _ w y hy
    obtain ⟨⟨a, aux⟩, w'⟩ := y
    obtain rfl : aux = s.aux := congrArg Prod.snd hy1
    exact h.mono aes D hle'

omit [Field E] [Algebra Bit E] in
/-- A delivered ceremony keeps the held keys. -/
private theorem deliveredRequest_keeps_keys {α : Type}
    (hash : Hash C (OracleComp (unifSpec + StreamWorld HashSpec C)))
    (program : ℕ → Tree → OracleComp (unifSpec + StreamWorld HashSpec C)
      (C.Party → PartyM (StreamWorld HashSpec C) C E RealSpec GenTree))
    (A : NetAdversary (StreamWorld HashSpec C) C E) (tree : Tree) (s : CeremonyState C A.State α) :
    (fun x => (x, x.2.held.keys)) <$> (TreeGeneration.deliveredRequest publicRoles hash circuits settings D ceremonies
        program noBaseMonitor.tree A tree).run s =
      (fun x => (x, s.held.keys)) <$> (TreeGeneration.deliveredRequest publicRoles hash circuits settings D
        ceremonies program noBaseMonitor.tree A tree).run s := by
  simp only [TreeGeneration.deliveredRequest, TreeGeneration.ceremonyRequest, StateT.run_bind, StateT.run_get, pure_bind]
  split_ifs <;> simp [StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_modify,
    StateT.run_pure, map_bind]

/-- A function that two maps of a computation agree on agrees on each output of the computation. -/
private theorem out_of_map_eq {γ δ : Type} (oa : OracleComp (unifSpec + StreamWorld HashSpec C) γ)
    (f g : γ → δ) (hfg : (fun x => (x, f x)) <$> oa = (fun x => (x, g x)) <$> oa)
    (w : World HashSpec C) (z : γ × World HashSpec C)
    (hz : z ∈ support ((simulateQ worldImpl oa).run w)) : f z.1 = g z.1 := by
  have h : ((z.1, f z.1), z.2) ∈ support ((simulateQ worldImpl
      ((fun x => (x, f x)) <$> oa)).run w) := by
    rw [simulateQ_map, StateT.run_map, support_map]
    exact ⟨z, hz, rfl⟩
  rw [hfg, simulateQ_map, StateT.run_map, support_map] at h
  obtain ⟨y, _, hy⟩ := h
  have h1 : y.1 = z.1 := congrArg (fun u => u.1.1) hy
  have h2 : g y.1 = f z.1 := congrArg (fun u => u.1.2) hy
  rw [← h2, h1]

omit [Field E] [Algebra Bit E] in
/-- The public part of the forger state is the public part of the dealer state when the held keys
have the public parameters of `keys`. -/
theorem forgerStateOf_public {σ α : Type} (keys held : C.Party → Option (Tsig.Keys C))
    (hparam : ∀ i, (held i).map (·.publicParam) = (keys i).map (·.publicParam))
    (s : CeremonyState C σ α) (hheld : s.held.keys = held) :
    (forgerStateOf keys s).held.public = s.held.public := by
  simp only [forgerStateOf, Held.public, hheld, hparam]

/-- **The invariant of the hybrid of the two mains**. The held keys are `held`, the states
agree, and the trees of the ceremonies on the program keys and on the held keys are settled
at `reference`. -/
def DealtGood {σ : Type} (keys held : C.Party → Option (Tsig.Keys C)) (dealt : C.Term → Seed)
    (trees : Fin (2 ^ LAYER_HEIGHT) → Option Tsig.BottomTree) (opened : Fin (2 ^ LAYER_HEIGHT) → Digest)
    (prefixL : QueryLog (Tsig.OperatorSpec C)) (reference : Tree → GenTree)
    (s : CeremonyState C σ (DealerSide C)) (w : World HashSpec C) : Prop :=
  s.held.keys = held ∧ DealtSideAgrees aes D keys trees opened prefixL s w ∧
    (∀ tree, Settled w (dealerTree (hiddenHash (romHash C aes) D).toHash (gameParam D keys) dealt
      tree) (reference tree)) ∧
    (∀ tree, Settled w (dealerTree (hiddenHash (romHash C aes) D).toHash (gameParam D held)
      (gameSeeds D held) tree) (reference tree))

omit [Field E] [Algebra Bit E] in
/-- The invariant holds in each larger world. -/
private theorem DealtGood.mono {σ : Type} {keys held : C.Party → Option (Tsig.Keys C)} {dealt : C.Term → Seed}
    {trees : Fin (2 ^ LAYER_HEIGHT) → Option Tsig.BottomTree} {opened : Fin (2 ^ LAYER_HEIGHT) → Digest}
    {prefixL : QueryLog (Tsig.OperatorSpec C)} {reference : Tree → GenTree}
    {s : CeremonyState C σ (DealerSide C)} {w w' : World HashSpec C}
    (h : DealtGood aes D keys held dealt trees opened prefixL reference s w) (hle : w ≤ w') :
    DealtGood aes D keys held dealt trees opened prefixL reference s w' :=
  ⟨h.1, h.2.1.mono aes D hle, fun tree => (h.2.2.1 tree).mono hle,
    fun tree => (h.2.2.2 tree).mono hle⟩

omit [Field E] [Algebra Bit E] in
/-- The invariant moves to a state with the same state of `Aux` and the same held keys, in a
larger world. -/
private theorem DealtGood.transfer {σ : Type} {keys held : C.Party → Option (Tsig.Keys C)}
    {dealt : C.Term → Seed}
    {trees : Fin (2 ^ LAYER_HEIGHT) → Option Tsig.BottomTree} {opened : Fin (2 ^ LAYER_HEIGHT) → Digest}
    {prefixL : QueryLog (Tsig.OperatorSpec C)} {reference : Tree → GenTree}
    (hparam : ∀ i, (held i).map (·.publicParam) = (keys i).map (·.publicParam))
    {s s' : CeremonyState C σ (DealerSide C)} {w w' : World HashSpec C}
    (h : DealtGood aes D keys held dealt trees opened prefixL reference s w)
    (haux : s'.aux = s.aux) (hkeys : s'.held.keys = s.held.keys) (hle : w ≤ w') :
    DealtGood aes D keys held dealt trees opened prefixL reference s' w' := by
  have hm := h.mono aes D hle
  obtain ⟨hheld, agrees, program, heldTrees⟩ := hm
  refine ⟨hkeys.trans hheld, ⟨forgerStateOf_public keys held hparam s' (hkeys.trans hheld), ?_, ?_,
    ?_, ?_⟩, program, heldTrees⟩
  · rw [haux]; exact agrees.log
  · rw [haux]; exact agrees.cache
  · rw [haux]; exact agrees.built
  · rw [haux]; exact agrees.opened

/-- **The main of the dealer keeps the invariant of the hybrid.** -/
theorem dealerMainImpl_keeps (A : DkgForger HashSpec C E) (top : GenTree)
    (init : DealerSide C) (dealt seeds : C.Term → Seed) (keys held : C.Party → Option (Tsig.Keys C))
    (trees : Fin (2 ^ LAYER_HEIGHT) → Option Tsig.BottomTree) (opened : Fin (2 ^ LAYER_HEIGHT) → Digest)
    (prefixL : QueryLog (Tsig.OperatorSpec C)) (reference : Tree → GenTree)
    (hparam : ∀ i, (held i).map (·.publicParam) = (keys i).map (·.publicParam))
    (q : ((unifSpec + HashSpec) + ((CeremonySpec C + (Tsig.OperatorSpec C + TopSessionSpec C)) +
      StateSpec A.net.State)).Domain)
    (s : CeremonyState C A.net.State (DealerSide C)) (w : World HashSpec C)
    (h : DealtGood aes D keys held dealt trees opened prefixL reference s w)
    (p : _) (hp : p ∈ support ((simulateQ worldImpl
      ((dealerMainImpl aes D K circuits settings ceremonies A top init dealt seeds keys q).run s)).run
        w)) :
    DealtGood aes D keys held dealt trees opened prefixL reference p.1.2 p.2 := by
  have hle := run_support_le _ w p hp
  rcases q with (n | x) | ((tree | (r | r)) | (_ | state))
  · have hs : p.1.2 = s := state_of_mem_support_map
      (liftM ((unifSpec + StreamWorld HashSpec C).query (.inl n)) :
        OracleComp (unifSpec + StreamWorld HashSpec C) _) (fun a => (a, s)) (fun y => y.2 = s)
      (fun _ => rfl) w p hp
    rw [hs]
    exact h.mono aes D hle
  · have hs : p.1.2 = s := state_of_mem_support_map
      (liftM ((unifSpec + StreamWorld HashSpec C).query (.inr (.inl x))) :
        OracleComp (unifSpec + StreamWorld HashSpec C) _) (fun a => (a, s)) (fun y => y.2 = s)
      (fun _ => rfl) w p hp
    rw [hs]
    exact h.mono aes D hle
  · change p ∈ support ((simulateQ worldImpl
      ((TreeGeneration.deliveredRequest publicRoles (hiddenHash (romHash C aes) D) circuits settings D
        ceremonies
        (dealerCeremonyParties (hiddenHash (romHash C aes) D) K circuits settings D dealt seeds keys)
        noBaseMonitor.tree (liftNet A.net) tree).run s)).run w) at hp
    exact h.transfer aes D hparam
      (out_of_map_eq (γ := (C.Party → Option GenTree) × CeremonyState C A.net.State (DealerSide C))
        _ (fun x => x.2.aux) (fun _ => s.aux)
        (deliveredRequest_keeps_aux D circuits settings ceremonies (hiddenHash (romHash C aes) D)
          (dealerCeremonyParties (hiddenHash (romHash C aes) D) K circuits settings D dealt seeds keys)
          (liftNet A.net) tree s) w p hp)
      (out_of_map_eq (γ := (C.Party → Option GenTree) × CeremonyState C A.net.State (DealerSide C))
        _ (fun x => x.2.held.keys) (fun _ => s.held.keys)
        (deliveredRequest_keeps_keys D circuits settings ceremonies (hiddenHash (romHash C aes) D)
          (dealerCeremonyParties (hiddenHash (romHash C aes) D) K circuits settings D dealt seeds keys)
          (liftNet A.net) tree s) w p hp) hle
  · obtain ⟨hheld, agrees, program, heldTrees⟩ := h
    obtain ⟨hs, agrees'⟩ := dealerMainImpl_request_keeps aes D K circuits settings ceremonies A top
      init dealt seeds keys trees opened prefixL r s w agrees p hp
    exact ⟨hs ▸ hheld, agrees', fun tree => (program tree).mono hle,
      fun tree => (heldTrees tree).mono hle⟩
  · obtain ⟨hheld, agrees, program, heldTrees⟩ := h
    obtain ⟨hs, agrees'⟩ := dealerMainImpl_topRequest_keeps aes D K circuits settings ceremonies A
      top init dealt seeds keys trees opened prefixL r s w agrees p hp
    exact ⟨hs ▸ hheld, agrees', fun tree => (program tree).mono hle,
      fun tree => (heldTrees tree).mono hle⟩
  · change p ∈ support ((simulateQ worldImpl (pure (s.adversary, s) :
      OracleComp (unifSpec + StreamWorld HashSpec C) _)).run w) at hp
    rw [out_of_mem_support_pure _ w p hp]
    exact h.mono aes D hle
  · change p ∈ support ((simulateQ worldImpl (pure ((), { s with adversary := state }) :
      OracleComp (unifSpec + StreamWorld HashSpec C) _)).run w) at hp
    rw [out_of_mem_support_pure _ w p hp]
    exact h.transfer aes D hparam rfl rfl hle

/-- **The dealer and the log prefix of the dealer state**. The values of the dealer are
`dealer`, and the log starts with `prefixL`. -/
def DealtLog {σ : Type} (dealer : Tsig.Dealer C) (prefixL : QueryLog (Tsig.OperatorSpec C))
    (s : CeremonyState C σ (DealerSide C)) : Prop :=
  s.aux.1.dealer = dealer ∧ prefixL <+: s.aux.2

/-- **The main of the dealer keeps its dealer and its log prefix** from each state and world with
the invariant of the hybrid. -/
theorem dealerMainImpl_keeps_log (A : DkgForger HashSpec C E) (top : GenTree)
    (init : DealerSide C) (dealt seeds : C.Term → Seed) (keys held : C.Party → Option (Tsig.Keys C))
    (trees : Fin (2 ^ LAYER_HEIGHT) → Option Tsig.BottomTree) (opened : Fin (2 ^ LAYER_HEIGHT) → Digest)
    (prefixL : QueryLog (Tsig.OperatorSpec C)) (reference : Tree → GenTree) (dealer : Tsig.Dealer C)
    (q : ((unifSpec + HashSpec) + ((CeremonySpec C + (Tsig.OperatorSpec C + TopSessionSpec C)) +
      StateSpec A.net.State)).Domain)
    (s : CeremonyState C A.net.State (DealerSide C)) (w : World HashSpec C)
    (h : DealtGood aes D keys held dealt trees opened prefixL reference s w)
    (hlog : DealtLog dealer prefixL s)
    (p : _) (hp : p ∈ support ((simulateQ worldImpl
      ((dealerMainImpl aes D K circuits settings ceremonies A top init dealt seeds keys q).run s)).run
        w)) :
    DealtLog dealer prefixL p.1.2 := by
  rcases q with (n | x) | ((tree | (r | r)) | (_ | state))
  · have hs : p.1.2 = s := state_of_mem_support_map
      (liftM ((unifSpec + StreamWorld HashSpec C).query (.inl n)) :
        OracleComp (unifSpec + StreamWorld HashSpec C) _) (fun a => (a, s)) (fun y => y.2 = s)
      (fun _ => rfl) w p hp
    rw [hs]
    exact hlog
  · have hs : p.1.2 = s := state_of_mem_support_map
      (liftM ((unifSpec + StreamWorld HashSpec C).query (.inr (.inl x))) :
        OracleComp (unifSpec + StreamWorld HashSpec C) _) (fun a => (a, s)) (fun y => y.2 = s)
      (fun _ => rfl) w p hp
    rw [hs]
    exact hlog
  · change p ∈ support ((simulateQ worldImpl
      ((TreeGeneration.deliveredRequest publicRoles (hiddenHash (romHash C aes) D) circuits settings D
        ceremonies
        (dealerCeremonyParties (hiddenHash (romHash C aes) D) K circuits settings D dealt seeds keys)
        noBaseMonitor.tree (liftNet A.net) tree).run s)).run w) at hp
    have haux : p.1.2.aux = s.aux :=
      out_of_map_eq (γ := (C.Party → Option GenTree) × CeremonyState C A.net.State (DealerSide C))
        _ (fun x => x.2.aux) (fun _ => s.aux)
        (deliveredRequest_keeps_aux D circuits settings ceremonies (hiddenHash (romHash C aes) D)
          (dealerCeremonyParties (hiddenHash (romHash C aes) D) K circuits settings D dealt seeds keys)
          (liftNet A.net) tree s) w p hp
    unfold DealtLog
    rw [haux]
    exact hlog
  · rw [dealerMainImpl_request_run, simulateQ_map, StateT.run_map, support_map] at hp
    obtain ⟨y, hy, rfl⟩ := hp
    simp only [dealerRequests, StateT.run_mk] at hy
    split_ifs at hy
    · rw [simulateQ_map, StateT.run_map, support_map] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      have k := answer_keeps (hiddenHash (romHash C aes) D).toHash s.aux.1 trees w h.2.1.cache
        h.2.1.built r x hx
      exact ⟨k.1.trans hlog.1, hlog.2.trans (List.prefix_append _ _)⟩
    · have hy1 := out_of_mem_support_pure _ w y hy
      obtain ⟨⟨a, aux⟩, w'⟩ := y
      obtain rfl : aux = s.aux := congrArg Prod.snd hy1
      exact hlog
  · rw [dealerMainImpl_topRequest_run, simulateQ_map, StateT.run_map, support_map] at hp
    obtain ⟨y, hy, rfl⟩ := hp
    simp only [dealerRequests, StateT.run_mk] at hy
    split_ifs at hy
    · rw [simulateQ_map, StateT.run_map, support_map] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      have k := topAnswer_keeps (hiddenHash (romHash C aes) D).toHash D top s.aux.1 trees w
        h.2.1.cache h.2.1.built r x hx
      exact ⟨k.1.trans hlog.1, hlog.2⟩
    · have hy1 := out_of_mem_support_pure _ w y hy
      obtain ⟨⟨a, aux⟩, w'⟩ := y
      obtain rfl : aux = s.aux := congrArg Prod.snd hy1
      exact hlog
  · change p ∈ support ((simulateQ worldImpl (pure (s.adversary, s) :
      OracleComp (unifSpec + StreamWorld HashSpec C) _)).run w) at hp
    rw [out_of_mem_support_pure _ w p hp]
    exact hlog
  · change p ∈ support ((simulateQ worldImpl (pure ((), { s with adversary := state }) :
      OracleComp (unifSpec + StreamWorld HashSpec C) _)).run w) at hp
    rw [out_of_mem_support_pure _ w p hp]
    exact hlog

/-- In each world in which the invariant `DealtGood` holds at the start state, the main of the
dealer has, with the state map of the eager trees, the law of the main of the flat forger. -/
theorem simulateQ_dealerMainImpl_lawEq_dealtGood (A : DkgForger HashSpec C E) (top : GenTree)
    (init : DealerSide C) (dealt seeds : C.Term → Seed) (keys held : C.Party → Option (Tsig.Keys C))
    (data : Dealt C) (trees : Fin (2 ^ LAYER_HEIGHT) → Option Tsig.BottomTree)
    (opened : Fin (2 ^ LAYER_HEIGHT) → Digest) (prefixL prefixR : QueryLog (Tsig.OperatorSpec C))
    (reference : Tree → GenTree) (hdata : ∀ tree, data.tree tree = some (reference tree))
    (hparam : ∀ i, (held i).map (·.publicParam) = (keys i).map (·.publicParam))
    (hbottom : ∀ b, data.bottom b = (trees b).map (·, opened b))
    {α : Type} (oa : OracleComp ((unifSpec + HashSpec) +
      ((CeremonySpec C + (Tsig.OperatorSpec C + TopSessionSpec C)) + StateSpec A.net.State)) α)
    (s : CeremonyState C A.net.State (DealerSide C)) :
    LawEq (DealtGood aes D keys held dealt trees opened prefixL reference s)
      ((fun p => (p.1, flatStateOf keys
        (dealtSideOf (fun b => some (trees b)) prefixL prefixR) p.2)) <$>
        (simulateQ (dealerMainImpl aes D K circuits settings ceremonies A top init dealt seeds keys)
          oa).run s)
      ((simulateQ (flatForgerImpl aes D K circuits settings ceremonies top data seeds keys A) oa).run
        (flatStateOf keys (dealtSideOf (fun b => some (trees b)) prefixL prefixR) s)) :=
  simulateQ_dealerMainImpl_lawEq_dealtSide aes D K circuits settings ceremonies A top init dealt seeds
    keys held data trees opened prefixL prefixR
    (DealtGood aes D keys held dealt trees opened prefixL reference)
    (fun _ _ _ h hle => h.mono aes D hle) reference hdata
    (fun _ _ tree h => h.2.2.1 tree) (fun _ _ tree h => h.2.2.2 tree) hparam (fun _ _ h => h.1)
    hbottom (fun _ _ h => h.2.1)
    (fun q s w h p hp => dealerMainImpl_keeps aes D K circuits settings ceremonies A top init dealt
      seeds keys held trees opened prefixL reference hparam q s w h p hp)
    oa s

end Steps

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing
