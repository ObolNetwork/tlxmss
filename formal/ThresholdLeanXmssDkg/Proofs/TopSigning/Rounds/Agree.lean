module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Rounds.Replay

/-!
# Replay of the top codeword search

At the dealer's opening for a stored bottom tree, the honest search and the simulator return the
same result and cache.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

variable {C : Committee}

/-- A search in the option monad that finds a trial passes the test of that trial. -/
private theorem findFirst_option_spec {κ β : Type} (trial : Nat → κ) (test : κ → Option (Option β)) :
    ∀ (fuel c : Nat) {k : κ} {x : β}, Wots.findFirst trial test c fuel = some (some (k, x)) →
      ∃ j, k = trial j ∧ test k = some (some x)
  | 0, c, k, x, h => by simp [Wots.findFirst] at h
  | fuel + 1, c, k, x, h => by
    simp only [Wots.findFirst] at h
    cases ht : test (trial c) with
    | none => simp [ht] at h
    | some r =>
      cases r with
      | some y =>
          simp [ht] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨c, rfl, ht⟩
      | none =>
          simp only [ht] at h
          exact findFirst_option_spec trial test fuel (c + 1) h

/-- A codeword search that reads off the cache reads the digest of the found randomizer, with its codeword. -/
private theorem read_messageDigest_of_findCodeword (c : HashSpec.QueryCache)
    (lanes : Array UInt64 → OracleComp HashSpec Lanes4) (publicParam : PublicParam) (layer : Layer) (e : UInt32)
    (msg : Array UInt64) (base : Randomizer) {k : Randomizer} {x : Vector (Fin CHAIN_LENGTH) V}
    (h : simulateQ c.toPartialImpl (Internal.findCodeword lanes publicParam layer e msg base 0 MAX_RANDOMIZER_TRIALS) =
      some (some (k, x))) :
    simulateQ c.toPartialImpl (codeword? <$> messageDigest lanes publicParam layer e msg k) = some (some x) := by
  rw [Internal.findCodeword_eq, Wots.findFirst_map_monad (fun oa => simulateQ c.toPartialImpl oa)
    (fun b => simulateQ_pure _ b) (fun x f => simulateQ_bind _ x f)] at h
  obtain ⟨_, -, h⟩ := findFirst_option_spec _ _ _ _ h
  exact h

/-- `topCodeword`, over the image of the hash. -/
theorem topCodeword_map_monad {m m' : Type → Type} [Monad m] [Monad m'] [LawfulMonad m] [LawfulMonad m']
    (φ : ∀ {β : Type}, m β → m' β) (map_pure : ∀ {β : Type} (b : β), φ (pure b) = pure b)
    (map_bind : ∀ {β γ : Type} (x : m β) (f : β → m γ), φ (x >>= f) = φ x >>= fun b => φ (f b))
    (hash : Tsig.Hash C m) (publicParam : PublicParam) (e : UInt32) (root ρ : Digest) :
    φ (topCodeword hash publicParam e root ρ) =
      topCodeword (Reduction.MapMonad.mapHash φ hash) publicParam e root ρ := by
  simp only [topCodeword, map_bind, findCodeword_map_monad φ map_pure map_bind]
  rfl

/-- A top signature that reads off the cache gives a read of the search of `realTopSearch` at the
opened value `F(A_rnd(top, e))` of the dealer, with the same randomizer. -/
private theorem read_topCodeword_of_otsSign (c : HashSpec.QueryCache) (publicParam : PublicParam) (seeds : C.Term → Seed)
    (e : UInt32) (root : Digest) {r : Randomizer} {chainValues : Vector Digest V}
    (h : simulateQ c.toPartialImpl (otsSign (hashOnly C).lanes publicParam (Tsig.thresholdPrf (hashOnly C) seeds) .top e
      root.toArray) = some (some (r, chainValues)))
    {ρ : Digest} (hρ : simulateQ c.toPartialImpl (Tsig.F (hashOnly C) seeds (.randomizer .top e)) = some ρ) :
    ∃ x, simulateQ c.toPartialImpl (topCodeword (hashOnly C) publicParam e root ρ) = some (some (r, x)) := by
  have hsplit : ∃ base x, simulateQ c.toPartialImpl (randomizerBase publicParam (Tsig.thresholdPrf (hashOnly C) seeds)
      .top e root.toArray) = some base ∧
      simulateQ c.toPartialImpl (Internal.findCodeword (hashOnly C).lanes publicParam .top e root.toArray base 0
        MAX_RANDOMIZER_TRIALS) = some (some (r, x)) := by
    simp only [otsSign, Internal.otsSignTrials, simulateQ_bind, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨base, hbase, found, hfound, hrest⟩ := h
    rcases found with _ | ⟨r', x⟩
    · simp at hrest
    · refine ⟨base, x, hbase, ?_⟩
      rw [hfound]
      simp only [simulateQ_bind, simulateQ_pure, Option.bind_eq_bind, Option.bind_eq_some_iff] at hrest
      obtain ⟨_, -, _, -, hrest⟩ := hrest
      simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hrest
      rw [hrest.1]
  obtain ⟨base, x, hbase, hfind⟩ := hsplit
  have hsearch : (do
        let base ← randomizerBase (m := OracleComp HashSpec) publicParam (Tsig.thresholdPrf (hashOnly C) seeds) .top e
          root.toArray
        Internal.findCodeword (hashOnly C).lanes publicParam .top e root.toArray base 0 MAX_RANDOMIZER_TRIALS) =
      (do
        let ρ ← Tsig.F (hashOnly C) seeds (.randomizer .top e)
        topCodeword (hashOnly C) publicParam e root ρ) := by
    simp only [randomizerBase, Tsig.thresholdPrf, topCodeword, bind_assoc, pure_bind]
  have hdealer := congrArg (fun oa => simulateQ c.toPartialImpl oa) hsearch
  simp only [simulateQ_bind, Option.bind_eq_bind, hbase, hfind, hρ, Option.bind_some] at hdealer
  exact ⟨x, hdealer.symm⟩

/-- A bottom tree that reads off the cache gives a read of its top signature. -/
private theorem read_otsSign_of_bottomTree (c : HashSpec.QueryCache) (publicParam : PublicParam) (seeds : C.Term → Seed)
    (top : Tsig.TopTree) (b : Fin (2 ^ LAYER_HEIGHT)) {tree : Tsig.BottomTree}
    (h : simulateQ c.toPartialImpl (Tsig.bottomTree (hashOnly C) publicParam seeds top b) = some (some tree)) :
    ∃ chainValues, simulateQ c.toPartialImpl (otsSign (hashOnly C).lanes publicParam
      (Tsig.thresholdPrf (hashOnly C) seeds) .top (UInt32.ofNat b.val) tree.root.toArray) =
        some (some (tree.topSignature.randomizer, chainValues)) := by
  simp only [Tsig.bottomTree, simulateQ_bind, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, -, _, -, root, -, found, hfound, hrest⟩ := h
  rcases found with _ | ⟨randomizer, chainValues⟩
  · simp at hrest
  · simp only [simulateQ_bind, Option.bind_eq_bind, Option.bind_eq_some_iff] at hrest
    obtain ⟨_, -, _, -, hrest⟩ := hrest
    split_ifs at hrest with hroot
    · simp at hrest
    · simp only [simulateQ_pure, Option.pure_def, Option.some.injEq] at hrest
      subst hrest
      exact ⟨chainValues, hfound⟩

/-- A hash-only computation that reads off the cache runs in the random-oracle model with no additional cell. -/
private theorem run_romImpl_liftComp_of_read {α : Type} (oa : OracleComp HashSpec α) (c : HashSpec.QueryCache) {a : α}
    (h : simulateQ c.toPartialImpl oa = some a) :
    (simulateQ HashSpec.romImpl (liftComp oa (unifSpec + HashSpec))).run c = pure (a, c) := by
  rw [QueryImpl.simulateQ_add_liftComp_right]
  exact QueryImpl.run_simulateQ_withCaching_eq_pure_of_toPartialImpl uniformSampleImpl _ h

/-- `F(x)` on the random-oracle hash is the lift of `F(x)` on the hash calls only. -/
theorem liftComp_F (seeds : C.Term → Seed) (x : Tsig.Point) :
    Tsig.F (Tsig.romHash C) seeds x = liftComp (Tsig.F (hashOnly C) seeds x) (unifSpec + HashSpec) := by
  rw [romHash_eq_mapHash]
  exact (Reduction.MapMonad.F_map_monad (fun y => liftComp y (unifSpec + HashSpec))
    (fun b => liftComp_pure _ b) (fun y f => liftComp_bind _ y f) (hashOnly C) seeds x).symm

/-- The message digest on the random-oracle hash is the lift of the digest on the hash calls only. -/
private theorem liftComp_messageDigest (publicParam : PublicParam) (layer : Layer) (e : UInt32) (msg : Array UInt64)
    (rho : Randomizer) :
    messageDigest (Tsig.romHash C).lanes publicParam layer e msg rho =
      liftComp (messageDigest (hashOnly C).lanes publicParam layer e msg rho) (unifSpec + HashSpec) := by
  rw [romHash_eq_mapHash]
  exact (th_map_monad (fun y => liftComp y (unifSpec + HashSpec))
    (fun b => liftComp_pure _ b) (fun y f => liftComp_bind _ y f) _ _ _ _).symm

/-- `topCodeword` on the random-oracle hash is the lift of `topCodeword` on the hash calls only. -/
private theorem liftComp_topCodeword (publicParam : PublicParam) (e : UInt32) (root ρ : Digest) :
    topCodeword (Tsig.romHash C) publicParam e root ρ =
      liftComp (topCodeword (hashOnly C) publicParam e root ρ) (unifSpec + HashSpec) := by
  rw [romHash_eq_mapHash]
  exact (topCodeword_map_monad (fun y => liftComp y (unifSpec + HashSpec))
    (fun b => liftComp_pure _ b) (fun y f => liftComp_bind _ y f) (hashOnly C) publicParam e root ρ).symm

/-- A second run of a hash-only computation on a larger cache gives the same output with no additional cell. -/
theorem run_romImpl_liftComp_rerun {α : Type} (oa : OracleComp HashSpec α) (c : HashSpec.QueryCache)
    {z : α × HashSpec.QueryCache}
    (hz : z ∈ support ((simulateQ HashSpec.romImpl (liftComp oa (unifSpec + HashSpec))).run c))
    {c' : HashSpec.QueryCache} (hle : z.2 ≤ c') :
    (simulateQ HashSpec.romImpl (liftComp oa (unifSpec + HashSpec))).run c' = pure (z.1, c') := by
  rw [QueryImpl.simulateQ_add_liftComp_right] at hz
  have hread := QueryImpl.simulateQ_toPartialImpl_snd_of_mem_support_run_simulateQ_withCaching uniformSampleImpl _ hz
  exact run_romImpl_liftComp_of_read oa c' (OracleSpec.QueryCache.simulateQ_toPartialImpl_mono hle _ hread)

/-- **The two searches agree under the replay.** On a state with the replay and a stored tree `b`,
at the opened value `ρ` of the dealer in the cache, `dealerSearch` and `realTopSearch` give the same
output with the same cache. -/
theorem run_dealerSearch_eq_run_realTopSearch (st : Tsig.SignerState C) (b : Fin (2 ^ LAYER_HEIGHT))
    (tree : Tsig.BottomTree) (c : HashSpec.QueryCache) (hreplay : stateReplay st c)
    (htree : st.trees b = some (some tree)) {ρ : Digest}
    (hρ : simulateQ c.toPartialImpl (Tsig.F (hashOnly C) st.dealer.seeds (.randomizer .top (topKey b))) = some ρ) :
    (simulateQ HashSpec.romImpl (dealerSearch (Tsig.romHash C) st b tree ρ)).run c =
      (simulateQ HashSpec.romImpl (realTopSearch (Tsig.romHash C) st b tree ρ)).run c := by
  obtain ⟨chainValues, hots⟩ := read_otsSign_of_bottomTree c _ _ _ b (hreplay b (some tree) htree)
  obtain ⟨x, htop⟩ := read_topCodeword_of_otsSign c _ _ (topKey b) tree.root hots hρ
  have hdigest : simulateQ c.toPartialImpl (codeword? <$> messageDigest (hashOnly C).lanes st.dealer.publicParam .top
      (topKey b) tree.root.toArray tree.topSignature.randomizer) = some (some x) := by
    simp only [topCodeword, simulateQ_bind, Option.bind_eq_bind, Option.bind_eq_some_iff] at htop
    obtain ⟨_, -, hfind⟩ := htop
    exact read_messageDigest_of_findCodeword c _ _ _ _ _ _ hfind
  rw [simulateQ_map, Option.map_eq_map, Option.map_eq_some_iff] at hdigest
  obtain ⟨digest, hdigest, hcode⟩ := hdigest
  rw [realTopSearch, liftComp_topCodeword, run_romImpl_liftComp_of_read _ c htop]
  simp only [dealerSearch, liftComp_F, liftComp_messageDigest, simulateQ_bind, StateT.run_bind,
    run_romImpl_liftComp_of_read _ c hρ, pure_bind, ite_true]
  simp only [run_romImpl_liftComp_of_read _ c hdigest, pure_bind,
    simulateQ_pure, StateT.run_pure, hcode, Option.map_some]

end ThresholdLeanXmss.Dkg.TreeGeneration
