module

public import ThresholdLeanXmss.Proofs.Correctness.Support

/-!
# The rare failure of an honest run, reduced to two searches

In the random-oracle model, an honest run outputs no signature at most as often as a search finds
no codeword after `KeyGen`.

The two searches are the top search and the bottom search of `honestSignature`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Tsig

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.Xmss.Internal (signRootWith cacheTreeWith)
open EthLib.Cryptography.HashSig (HashSpec)
open Reduction.MapMonad (mapHash honestSignature_map_monad chainRow_map_monad treeRoot_map_monad
  thresholdPrf_map_monad dealerKeyGen_map_monad topTree_map_monad)

variable {C : Committee}

/-- A computation with coins and hash queries. -/
abbrev RomComp (α : Type) := OracleComp (unifSpec + HashSpec) α

/-! ## Runs in the random-oracle model -/

/-- A computation that runs after an event and is not read keeps the probability of the event. -/
theorem prEvent_append {α β γ δ : Type} (V : RomComp α) (K : α → RomComp γ) (proj : α → β) (g : α → γ → δ)
    (cache : HashSpec.QueryCache) (E : β → Prop) (P : δ → Prop) (hP : ∀ a c, P (g a c) ↔ E (proj a)) :
    Pr{let x ← (simulateQ HashSpec.romImpl (V >>= fun a => K a >>= fun c => pure (g a c))).run' cache}[P x] =
      Pr{let y ← (simulateQ HashSpec.romImpl (proj <$> V)).run' cache}[E y] := by
  have hR : Pr{let y ← (simulateQ HashSpec.romImpl (proj <$> V)).run' cache}[E y] =
      Pr{let z ← (simulateQ HashSpec.romImpl V).run cache}[E (proj z.1)] := by
    rw [simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map, prEvent_map]
  rw [hR, run'_simulateQ_romImpl_bind]
  have key := prEvent_bind_congr_of_forall ((simulateQ HashSpec.romImpl V).run cache)
    (fun z => (simulateQ HashSpec.romImpl (K z.1 >>= fun c => pure (g z.1 c))).run' z.2)
    (fun z => (pure z : ProbComp _)) (fun _ x => P x) (fun _ w => E (proj w.1)) fun z => ?_
  · simpa only [prEvent_norm, bind_assoc, pure_bind] using key
  have hsupp : ∀ x ∈ support ((simulateQ HashSpec.romImpl (K z.1 >>= fun c => pure (g z.1 c))).run' z.2),
      P x ↔ E (proj z.1) := fun x hx => by
    obtain ⟨c, -, hc⟩ := (mem_support_bind_iff _ _ _).1 (support_simulateQ_run'_subset _ _ _ hx)
    rw [support_pure, Set.mem_singleton_iff] at hc
    rw [hc]
    exact hP _ _
  by_cases hz : E (proj z.1)
  · rw [(prEvent_eq_one_iff _ _).2 fun x hx => (hsupp x hx).2 hz,
      (prEvent_eq_one_iff _ _).2 fun w hw => by rw [support_pure, Set.mem_singleton_iff] at hw; rwa [hw]]
  · rw [(prEvent_eq_zero_iff _ _).2 fun x hx => fun h => hz ((hsupp x hx).1 h),
      (prEvent_eq_zero_iff _ _).2 fun w hw => by rw [support_pure, Set.mem_singleton_iff] at hw; rwa [hw]]

/-- Two computations after a common prefix commute in the random-oracle model.

The proof uses `run_bind_bind_comm`. -/
theorem prEvent_comm {α β γ δ : Type} (A : RomComp α) (X : α → RomComp β) (Y : α → RomComp γ)
    (W : α → β → γ → RomComp δ) (cache : HashSpec.QueryCache) (P : δ → Prop) :
    Pr{let y ← (simulateQ HashSpec.romImpl
          (A >>= fun a => X a >>= fun b => Y a >>= fun r => W a b r)).run' cache}[P y] =
      Pr{let y ← (simulateQ HashSpec.romImpl
          (A >>= fun a => Y a >>= fun r => X a >>= fun b => W a b r)).run' cache}[P y] := by
  rw [run'_simulateQ_romImpl_bind, run'_simulateQ_romImpl_bind]
  refine EvalDistEq.prEvent_eq (EvalDistEq.bind_right _ fun z => ?_) P
  rw [StateT.run'_eq, StateT.run'_eq]
  exact (run_bind_bind_comm (X z.1) (Y z.1) (W z.1) z.2).map Prod.fst

/-- A result of the random-oracle model is a result with the hash of a table.

The proof uses `exists_agreesWithFn_mem_support_simulateQ_unifFwdAnswerImpl_iff` of VCVio. -/
theorem exists_table {α : Type} (oa : RomComp α) (cache : HashSpec.QueryCache) {x : α}
    (hx : x ∈ support ((simulateQ HashSpec.romImpl oa).run' cache)) :
    ∃ f : QueryImpl HashSpec Id, cache.AgreesWithFn f ∧ x ∈ support (simulateQ (unifFwdAnswerImpl f) oa) := by
  rw [StateT.run'_eq, support_map] at hx
  obtain ⟨⟨x, cache'⟩, hx, rfl⟩ := hx
  obtain ⟨f, hf, hx⟩ := (exists_agreesWithFn_mem_support_simulateQ_unifFwdAnswerImpl_iff oa cache x).2 ⟨cache', hx⟩
  exact ⟨f, hf, hx⟩

/-! ## The two searches -/

/-- The top search of bottom tree `b`, namely the rows, the root and the top signature of the root,
with no check. -/
def topSearch {m : Type → Type} [Monad m] (hash : Hash C m) (dealer : Dealer C) (b : Fin (2 ^ LAYER_HEIGHT)) :
    m (Option (Randomizer × Vector Digest V)) := do
  let cpk ← ofFnInOrder (2 ^ LAYER_HEIGHT) fun k =>
    ofFnInOrder V fun i => chainRow hash dealer.publicParam dealer.seeds (bottomKey b k) i
  let tree : BottomTree :=
    ⟨cpk, Vector.replicate _ ⟨0, 0⟩, ⟨0, 0⟩, ⟨⟨0, 0⟩, Vector.replicate V ⟨0, 0⟩, Vector.replicate LAYER_HEIGHT ⟨0, 0⟩⟩⟩
  let root ← treeRoot hash dealer.publicParam .bottom tree.ends b.val
  otsSign hash.lanes dealer.publicParam (thresholdPrf hash dealer.seeds) .top (UInt32.ofNat b.val) root.toArray

/-- The bottom search of a leaf index for a message, the one-time signature of `honestSignature`. -/
def bottomSearch {m : Type → Type} [Monad m] (hash : Hash C m) (dealer : Dealer C) (leafIndex : LeafIndex)
    (message : Message) : m (Option (Randomizer × Vector Digest V)) :=
  otsSign hash.lanes dealer.publicParam (thresholdPrf hash dealer.seeds) .bottom leafIndex message.toArray

/-! ## Facts with a fixed hash

The implications between the outputs come from `quorumRun_answer`, `quorumSign_eq` and
`bottomTree_run`. -/

/-- With a fixed hash, an honest tail with no signature has no honest signature. -/
theorem honestSignature_of_honestTail (hash : Hash C Id) (dealer : Dealer C) (J : C.Quorum) (leafIndex : LeafIndex)
    (message : Message) (h : (honestTail hash dealer J leafIndex message).run = none) :
    (honestSignature hash dealer leafIndex message).run = none := by
  rw [honestTail, Id.run_bind, quorumRun_answer, quorumSign_eq] at h
  revert h
  cases (honestSignature hash dealer leafIndex message).run with
  | none => exact fun _ => rfl
  | some σ => exact fun h => absurd h (by simp)

/-- With a fixed hash and the honest top tree, `honestSignature` gives nothing only if a search
finds no codeword. The top check passes by `bottomTree_run`. -/
theorem searches_of_honestSignature (hash : Hash C Id) (dealer : Dealer C)
    (htop : dealer.top = (topTree hash dealer.publicParam dealer.seeds).run) (leafIndex : LeafIndex)
    (message : Message) (h : (honestSignature hash dealer leafIndex message).run = none) :
    (topSearch hash dealer (treeOf leafIndex)).run = none ∨ (bottomSearch hash dealer leafIndex message).run = none := by
  rw [or_iff_not_imp_left]
  intro hs
  obtain ⟨found, hfound⟩ := Option.ne_none_iff_exists'.mp hs
  have hrel := relatedKey_keyGenFrom hash dealer htop ⟨0, 0, 0, 0⟩
  have hB := bottomTree_run hrel (treeOf leafIndex)
  have hcache : ((cacheTreeWith hash.lanes (dealerPrf hash dealer)
      (Internal.keyGenFrom hash.lanes (dealerPrf hash dealer) ⟨0, 0, 0, 0⟩).run.2 (treeOf leafIndex).val).run.top).isOk =
      true := by
    rw [topSearch, Id.run_bind, HashSig.ofFnInOrder_run, Id.run_bind, treeRoot_bottom hash dealer (treeOf leafIndex) _
      (by simp [HashSig.ofFnInOrder_run])] at hfound
    simp only [cacheTreeWith, signRootWith, Id.run_bind, hrel.publicParam_eq, otsSign_dealerPrf]
    rw [← hrel.publicParam_eq] at hfound
    erw [hfound]
    rfl
  obtain ⟨tree, htree⟩ : ∃ tree, (bottomTree hash dealer.publicParam dealer.seeds dealer.top (treeOf leafIndex)).run =
      some tree := by
    revert hB hcache
    cases (cacheTreeWith hash.lanes (dealerPrf hash dealer)
      (Internal.keyGenFrom hash.lanes (dealerPrf hash dealer) ⟨0, 0, 0, 0⟩).run.2 (treeOf leafIndex).val).run.top with
    | error _ => exact fun _ h => absurd h (by simp [Except.isOk, Except.toBool])
    | ok _ =>
      intro hB _
      cases ht : (bottomTree hash dealer.publicParam dealer.seeds dealer.top (treeOf leafIndex)).run with
      | none => rw [ht] at hB; simp [Except.toOption] at hB
      | some tree => exact ⟨tree, rfl⟩
  rw [honestSignature, Id.run_bind, htree] at h
  dsimp only at h
  rw [Id.run_bind] at h
  revert h
  rw [bottomSearch]
  cases (otsSign hash.lanes dealer.publicParam (thresholdPrf hash dealer.seeds) .bottom leafIndex message.toArray).run with
  | none => exact fun _ => rfl
  | some found => exact fun h => absurd h (by simp)

/-! ## The computations with the hash of a table -/

section Table

variable (f : QueryImpl HashSpec Id)

/-- The top search, over the image of a map of monads. -/
theorem topSearch_map_monad {m m' : Type → Type} [Monad m] [Monad m'] [LawfulMonad m] [LawfulMonad m']
    (φ : ∀ {β : Type}, m β → m' β) (map_pure : ∀ {β : Type} (b : β), φ (pure b) = pure b)
    (map_bind : ∀ {β γ : Type} (x : m β) (g : β → m γ), φ (x >>= g) = φ x >>= fun b => φ (g b))
    (hash : Hash C m) (dealer : Dealer C) (b : Fin (2 ^ LAYER_HEIGHT)) :
    φ (topSearch hash dealer b) = topSearch (mapHash φ hash) dealer b := by
  simp only [topSearch, map_bind, HashSig.ofFnInOrder_map_monad φ map_pure map_bind,
    chainRow_map_monad φ map_pure map_bind, treeRoot_map_monad φ map_pure map_bind,
    otsSign_map_monad φ map_pure map_bind, thresholdPrf_map_monad φ map_pure map_bind]
  rfl

theorem simulateQ_topSearch (dealer : Dealer C) (b : Fin (2 ^ LAYER_HEIGHT)) :
    simulateQ (unifFwdAnswerImpl f) (topSearch (romHash C) dealer b) =
      pure (topSearch (tableHash C f) dealer b).run := by
  rw [topSearch_map_monad _ (tableSim_pure f) (tableSim_bind f), mapHash_romHash,
    ← topSearch_map_monad idProb idProb_pure idProb_bind]

theorem simulateQ_bottomSearch (dealer : Dealer C) (leafIndex : LeafIndex) (message : Message) :
    simulateQ (unifFwdAnswerImpl f) (bottomSearch (romHash C) dealer leafIndex message) =
      pure (bottomSearch (tableHash C f) dealer leafIndex message).run := by
  rw [bottomSearch, bottomSearch, otsSign_map_monad _ (tableSim_pure f) (tableSim_bind f),
    thresholdPrf_map_monad _ (tableSim_pure f) (tableSim_bind f)]
  change otsSign (mapHash (simulateQ (unifFwdAnswerImpl f)) (romHash C)).lanes _
    (thresholdPrf (mapHash (simulateQ (unifFwdAnswerImpl f)) (romHash C)) _) _ _ _ = _
  rw [mapHash_romHash, ← thresholdPrf_map_monad idProb idProb_pure idProb_bind]
  exact (otsSign_map_monad idProb idProb_pure idProb_bind _ _ _ _ _ _).symm

theorem simulateQ_honestSignature (dealer : Dealer C) (leafIndex : LeafIndex) (message : Message) :
    simulateQ (unifFwdAnswerImpl f) (honestSignature (romHash C) dealer leafIndex message) =
      pure (honestSignature (tableHash C f) dealer leafIndex message).run := by
  rw [honestSignature_map_monad _ (tableSim_pure f) (tableSim_bind f), mapHash_romHash,
    ← honestSignature_map_monad idProb idProb_pure idProb_bind]

theorem simulateQ_dealerKeyGen :
    simulateQ (unifFwdAnswerImpl f) (dealerKeyGen (romHash C)) = dealerKeyGen (mapHash idProb (tableHash C f)) := by
  rw [dealerKeyGen_map_monad _ (tableSim_pure f) (tableSim_bind f) (romHash C) (simulateQ_table_liftM_prob f),
    mapHash_romHash]

/-- A dealer of `KeyGen` with the hash of a table holds the honest top tree. -/
theorem top_of_mem_support_dealerKeyGen {dealer : Dealer C}
    (h : dealer ∈ support (dealerKeyGen (mapHash idProb (tableHash C f)))) :
    dealer.top = (topTree (tableHash C f) dealer.publicParam dealer.seeds).run := by
  simp only [dealerKeyGen, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at h
  obtain ⟨publicParam, -, seeds, -, pairKeys, -, top, htop, rfl⟩ := h
  have hmap := topTree_map_monad idProb idProb_pure idProb_bind (tableHash C f) (lanes2 publicParam)
    fun T => lanes4 (seeds T)
  erw [← hmap, support_pure, Set.mem_singleton_iff] at htop
  exact htop

end Table

/-! ## The reduction

The bound is the sum of two experiments, each one `KeyGen` and then one search, from any cache.
The searches stay in the order of the scheme, and no independence between them is necessary. -/

/-- An honest run fails at most as often as `honestSignature` after `KeyGen`. -/
theorem prEvent_honestRun_le (J : C.Quorum) (leafIndex : LeafIndex) (message : Message)
    (cache : HashSpec.QueryCache) :
    Pr{let z ← (simulateQ HashSpec.romImpl
          (honestRun (scheme C (romHash C)) (romHash C) J leafIndex message)).run' cache}[z = none] ≤
      Pr{let s ← (simulateQ HashSpec.romImpl (dealerKeyGen (romHash C) >>= fun dealer =>
        honestSignature (romHash C) dealer leafIndex message)).run' cache}[s = none] := by
  let K := dealerKeyGen (romHash C)
  let T := fun dealer => honestTail (romHash C) dealer J leafIndex message
  let S := fun dealer => honestSignature (romHash C) dealer leafIndex message
  have hfirst := prEvent_append (K >>= fun d => T d >>= fun z => pure (d, z)) (fun w => S w.1) Prod.snd
    (fun w s => (w, s)) cache (· = none) (fun x => x.1.2 = none) fun _ _ => Iff.rfl
  have hlast := prEvent_append (K >>= fun d => S d >>= fun s => pure (d, s)) (fun w => T w.1) Prod.snd
    (fun w z => ((w.1, z), w.2)) cache (· = none) (fun x => x.2 = none) fun _ _ => Iff.rfl
  simp only [bind_assoc, pure_bind, map_bind, map_pure] at hfirst hlast
  rw [honestRun_eq]
  change _ ≤ Pr{let s ← (simulateQ HashSpec.romImpl (K >>= S)).run' cache}[s = none]
  rw [show (K >>= S) = K >>= fun d => S d >>= fun s => pure s by simp only [bind_pure], ← hlast,
    show (K >>= T) = K >>= fun d => T d >>= fun z => pure z by simp only [bind_pure], ← hfirst,
    prEvent_comm K T S fun d z s => pure ((d, z), s)]
  refine prEvent_mono_of_support _ _ _ fun x hx hz => ?_
  obtain ⟨f, -, hx⟩ := exists_table _ cache hx
  simp only [K, S, T, tableSim_bind, simulateQ_dealerKeyGen, simulateQ_honestSignature, simulateQ_honestTail,
    tableSim_pure, pure_bind, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hx
  obtain ⟨dealer, -, rfl⟩ := hx
  exact honestSignature_of_honestTail (tableHash C f) dealer J leafIndex message hz

/-- `honestSignature` after `KeyGen` fails at most as often as its two searches. -/
theorem prEvent_honestSignature_le (leafIndex : LeafIndex) (message : Message) (cache : HashSpec.QueryCache) :
    Pr{let s ← (simulateQ HashSpec.romImpl (dealerKeyGen (romHash C) >>= fun dealer =>
        honestSignature (romHash C) dealer leafIndex message)).run' cache}[s = none] ≤
      Pr{let t ← (simulateQ HashSpec.romImpl (dealerKeyGen (romHash C) >>= fun dealer =>
        topSearch (romHash C) dealer (treeOf leafIndex))).run' cache}[t = none] +
      Pr{let o ← (simulateQ HashSpec.romImpl (dealerKeyGen (romHash C) >>= fun dealer =>
        bottomSearch (romHash C) dealer leafIndex message)).run' cache}[o = none] := by
  let K := dealerKeyGen (romHash C)
  let S := fun dealer => honestSignature (romHash C) dealer leafIndex message
  let A := fun dealer => topSearch (romHash C) dealer (treeOf leafIndex)
  let B := fun dealer => bottomSearch (romHash C) dealer leafIndex message
  have hS := prEvent_append (K >>= fun d => S d >>= fun s => pure (d, s))
    (fun w => A w.1 >>= fun t => B w.1 >>= fun o => pure (t, o)) Prod.snd
    (fun w p => (p, w.2)) cache (· = none) (fun x => x.2 = none) fun _ _ => Iff.rfl
  have hS' := prEvent_comm K S (fun d => A d >>= fun t => B d >>= fun o => pure (t, o)) (fun _ s p => pure (p, s))
    cache fun x => x.2 = none
  have hA := prEvent_append (K >>= fun d => A d >>= fun t => pure (d, t))
    (fun w => B w.1 >>= fun o => S w.1 >>= fun s => pure (o, s)) Prod.snd
    (fun w p => ((w.2, p.1), p.2)) cache (· = none) (fun x => x.1.1 = none) fun _ _ => Iff.rfl
  have hB := prEvent_append (K >>= fun d => B d >>= fun o => pure (d, o))
    (fun w => A w.1 >>= fun t => S w.1 >>= fun s => pure (t, s)) Prod.snd
    (fun w p => ((p.1, w.2), p.2)) cache (· = none) (fun x => x.1.2 = none) fun _ _ => Iff.rfl
  have hB' := prEvent_comm K B A (fun d o t => S d >>= fun s => pure ((t, o), s)) cache fun x => x.1.2 = none
  simp only [bind_assoc, pure_bind, map_bind, map_pure, bind_pure] at hS hS' hA hB hB'
  change Pr{let s ← (simulateQ HashSpec.romImpl (K >>= S)).run' cache}[s = none] ≤
    Pr{let t ← (simulateQ HashSpec.romImpl (K >>= A)).run' cache}[t = none] +
      Pr{let o ← (simulateQ HashSpec.romImpl (K >>= B)).run' cache}[o = none]
  rw [← hS, hS', ← hA, ← hB, hB']
  refine (prEvent_mono_of_support _ (fun x : (_ × _) × _ => x.2 = none)
    (fun x : (_ × _) × _ => x.1.1 = none ∨ x.1.2 = none) fun x hx hs => ?_).trans
    (prEvent_or_le _ (fun x : (_ × _) × _ => x.1.1 = none) fun x : (_ × _) × _ => x.1.2 = none)
  obtain ⟨f, -, hx⟩ := exists_table _ cache hx
  simp only [K, S, A, B, tableSim_bind, simulateQ_dealerKeyGen, simulateQ_honestSignature, simulateQ_topSearch,
    simulateQ_bottomSearch, tableSim_pure, pure_bind, support_bind, support_pure, Set.mem_iUnion,
    Set.mem_singleton_iff] at hx
  obtain ⟨dealer, hdealer, rfl⟩ := hx
  exact searches_of_honestSignature (tableHash C f) dealer (top_of_mem_support_dealerKeyGen f hdealer) leafIndex
    message hs

end ThresholdLeanXmss.Tsig
