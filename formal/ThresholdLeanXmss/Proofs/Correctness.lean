module

public import ThresholdLeanXmss.Proofs.Correctness.Failure

/-!
# Proofs: the signing correctness of threshold leanXMSS

An honest run fails at most as often as two experiments together, one for each randomizer search.

Each experiment is `KeyGen` and then one search. Its bound needs a cache that avoids each trial
input of that search at the leaf index, for each public parameter.

`prEvent_findCodeword_none` bounds the miss of each search by `(1 - |C| / 2^128)^(2^32)`.

`Failure.lean` turns the two misses into the failure bound `signingFailureBound`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Tsig

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)

variable {C : Committee}

/- A concrete height or trial count would let Lean unfold a whole tree or search. -/
attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

/-- The lane hash of the random-oracle hash is the hash query of the single-signer game. -/
theorem romHash_lanes : (romHash C).lanes = Unforgeability.queryH := rfl

/-! ## The run before a search hashes no trial input -/

section Avoid

variable (layer : Layer) (key : UInt32) (k : ℕ)

theorem mapM_avoids {α β : Type} (g : α → RomComp β)
    (hg : ∀ a, IsQueryBoundP (g a) (IsTrialQuery (Address.msg layer key) k) 0) (l : List α) :
    IsQueryBoundP (l.mapM g) (IsTrialQuery (Address.msg layer key) k) 0 := by
  unfold List.mapM
  suffices h : ∀ acc, IsQueryBoundP (List.mapM.loop g l acc) (IsTrialQuery (Address.msg layer key) k) 0 from h []
  induction l with
  | nil => exact fun _ => isQueryBoundP_pure _ _ _
  | cons a l ih => exact fun acc => isQueryBoundP_bind_zero _ _ (hg a) fun b => ih (b :: acc)

theorem F_avoids (seeds : C.Term → Seed) (x : Point) :
    IsQueryBoundP (F (romHash C) seeds x) (IsTrialQuery (Address.msg layer key) k) 0 := by
  refine isQueryBoundP_bind_zero _ _ (mapM_avoids layer key k _ (fun T => ?_) _) fun _ => isQueryBoundP_pure _ _ _
  refine (isQueryBoundP_map_iff _ _ _).2 ((isQueryBoundP_map_iff _ _ _).2 ?_)
  change IsQueryBoundP (liftM (OracleSpec.query (spec := unifSpec + HashSpec)
    (Sum.inr (prfHashInput (seeds T) x)))) _ 0
  refine (isQueryBoundP_query_iff _ _ _).2 fun ⟨publicParam, payload, _, h⟩ => ?_
  exact absurd h (prfHashInput_ne_thInput _ _ publicParam _ payload)

theorem lanes_avoids (publicParam : PublicParam) (address : Address) (h : address ≠ Address.msg layer key)
    (payload : Array UInt64) :
    IsQueryBoundP ((romHash C).lanes (thInput publicParam address payload)) (IsTrialQuery (Address.msg layer key) k)
      0 := by
  rw [romHash_lanes]
  exact isQueryBoundP_queryH_of_ne k publicParam payload h

theorem th_avoids (publicParam : PublicParam) (address : Address) (h : address ≠ Address.msg layer key)
    (payload : Array UInt64) :
    IsQueryBoundP (th (romHash C).lanes publicParam address payload) (IsTrialQuery (Address.msg layer key) k) 0 :=
  isQueryBoundP_bind_zero _ _ (lanes_avoids layer key k publicParam address h payload) fun _ =>
    isQueryBoundP_pure _ _ _

theorem thresholdPrf_avoids (seeds : C.Term → Seed) (publicParam : PublicParam) (address : Address)
    (suffix : Array UInt64) :
    IsQueryBoundP (thresholdPrf (romHash C) seeds publicParam address suffix)
      (IsTrialQuery (Address.msg layer key) k) 0 := by
  cases address with
  | prf =>
    exact isQueryBoundP_bind_zero _ _ (F_avoids layer key k _ _) fun _ =>
      isQueryBoundP_bind_zero _ _ (F_avoids layer key k _ _) fun _ => isQueryBoundP_pure _ _ _
  | rnd =>
    exact isQueryBoundP_bind_zero _ _ (F_avoids layer key k _ _) fun _ =>
      lanes_avoids layer key k publicParam _ (by intro h; cases h) _
  | _ => exact isQueryBoundP_pure _ _ _

theorem chain_avoids (publicParam : PublicParam) (layer' : Layer) (e : UInt32) (i : Fin V) (start steps : ℕ)
    (h : start + steps < CHAIN_LENGTH) (value : Digest) :
    IsQueryBoundP (chain (romHash C).lanes publicParam layer' e i start steps h value)
      (IsTrialQuery (Address.msg layer key) k) 0 :=
  chain_isQueryBoundP_zero _ (fun _ _ => th_avoids layer key k _ _ (by intro h; cases h) _) _ _ _ _

theorem treeRoot_avoids (publicParam : PublicParam) (layer' : Layer) (ends : ℕ → Vector Digest V) (j : ℕ) :
    IsQueryBoundP (treeRoot (romHash C) publicParam layer' ends j) (IsTrialQuery (Address.msg layer key) k) 0 := by
  unfold treeRoot
  exact merkleNode_isQueryBoundP_zero _ _ (fun _ => th_avoids layer key k _ _ (by intro h; cases h) _)
    (fun _ _ _ => th_avoids layer key k _ _ (by intro h; cases h) _) _

theorem chainEnds_avoids (publicParam : PublicParam) (seeds : C.Term → Seed) (layer' : Layer) (e : UInt32) :
    IsQueryBoundP (chainEnds (romHash C) publicParam seeds layer' e) (IsTrialQuery (Address.msg layer key) k) 0 :=
  isQueryBoundP_bind_zero _ _ (isQueryBoundP_bind_zero _ _ (ofFnInOrder_isQueryBoundP_zero _ _ fun _ =>
    thresholdPrf_avoids layer key k _ _ _ _) fun _ => isQueryBoundP_pure _ _ _) fun _ =>
    ofFnInOrder_isQueryBoundP_zero _ _ fun _ => chain_avoids layer key k _ _ _ _ _ _ _ _

theorem dealerKeyGen_avoids :
    IsQueryBoundP (dealerKeyGen (romHash C)) (IsTrialQuery (Address.msg layer key) k) 0 := by
  have hcoins : ∀ {β : Type} (x : ProbComp β),
      IsQueryBoundP (liftM x : RomComp β) (IsTrialQuery (Address.msg layer key) k) 0 := fun x =>
    (isQueryBoundP_liftM_isRight x).of_imp fun t ht => by
      rcases t with _ | _
      · exact ht.elim
      · rfl
  refine isQueryBoundP_bind_zero _ _ (hcoins _) fun _ => isQueryBoundP_bind_zero _ _ (hcoins _) fun _ =>
    isQueryBoundP_bind_zero _ _ (hcoins _) fun _ => isQueryBoundP_bind_zero _ _ ?_ fun _ => isQueryBoundP_pure _ _ _
  exact isQueryBoundP_bind_zero _ _ (ofFnInOrder_isQueryBoundP_zero _ _ fun _ => chainEnds_avoids layer key k _ _ _ _)
    fun _ => isQueryBoundP_bind_zero _ _ (treeRoot_avoids layer key k _ _ _ _) fun _ => isQueryBoundP_pure _ _ _

theorem chainRow_avoids (publicParam : PublicParam) (seeds : C.Term → Seed) (e : UInt32) (i : Fin V) :
    IsQueryBoundP (chainRow (romHash C) publicParam seeds e i) (IsTrialQuery (Address.msg layer key) k) 0 := by
  refine isQueryBoundP_bind_zero _ _ (F_avoids layer key k _ _) fun _ =>
    isQueryBoundP_bind_zero _ _ (F_avoids layer key k _ _) fun _ =>
    isQueryBoundP_bind_zero _ _ (F_avoids layer key k _ _) fun _ => ?_
  exact isQueryBoundP_bind_zero _ _ (th_avoids layer key k _ _ (by intro h; cases h) _) fun _ =>
    isQueryBoundP_bind_zero _ _ (th_avoids layer key k _ _ (by intro h; cases h) _) fun _ =>
    isQueryBoundP_bind_zero _ _ (th_avoids layer key k _ _ (by intro h; cases h) _) fun _ => isQueryBoundP_pure _ _ _

end Avoid

/-! ## One search -/

/-- The probability that all `2^32` trials of one search miss the code. -/
abbrev searchFailure : ℝ≥0∞ := (((2 ^ 128 - CODE_SIZE : ℕ) : ℝ≥0∞) / 2 ^ 128) ^ MAX_RANDOMIZER_TRIALS

/-- A one-time signature under `thresholdPrf` rarely misses a codeword.

From a cache with no trial input of the key, the miss has probability at most `searchFailure`.

The proof is that of EthLib `prEvent_otsSign_none_le`.

It uses the exact bound of `prEvent_findCodeword_none`. -/
theorem prEvent_otsSign_none (publicParam : PublicParam) (seeds : C.Term → Seed) (layer : Layer) (e : UInt32)
    (msg : Array UInt64) (cache : HashSpec.QueryCache)
    (hcache : CacheAvoids (IsTrialQuery (Address.msg layer e) (msg.size + 2)) cache) :
    Pr{let z ← (simulateQ HashSpec.romImpl
      (otsSign (romHash C).lanes publicParam (thresholdPrf (romHash C) seeds) layer e msg)).run' cache}[z = none] ≤
      searchFailure := by
  unfold otsSign Internal.otsSignTrials
  refine prEvent_run'_romImpl_bind_le (CacheAvoids (IsTrialQuery (Address.msg layer e) (msg.size + 2))) _ _ _
    (fun z hz => cache_eq_none_of_mem_support_run_romImpl
      (isQueryBoundP_bind_zero _ _ (thresholdPrf_avoids layer e _ _ _ _ _) fun _ => isQueryBoundP_pure _ _ _)
      hcache hz) fun base c hc => ?_
  rw [run'_simulateQ_romImpl_bind]
  refine (prEvent_bind_le_prEvent_of_support _ _ (fun z => z.1 = none) _ fun z _ hz => ?_).trans ?_
  · rcases z with ⟨_ | ⟨rho, x⟩, c'⟩
    · exact absurd rfl hz
    · dsimp only
      rw [← bind_assoc]
      exact prEvent_run'_romImpl_bind_pure_some _ (fun y => (rho, y)) _
  · rw [prEvent_run_romImpl_fst _ _ fun r => r = none]
    refine (prEvent_findCodeword_none publicParam layer e msg base c fun j _ => hc _ ⟨publicParam, _, ?_, rfl⟩).le
    rw [Array.size_append]
    rfl

/-- The bottom search after `KeyGen` fails with probability at most `searchFailure`. -/
theorem prEvent_bottomSearch_none (leafIndex : LeafIndex) (message : Message) (cache : HashSpec.QueryCache)
    (hcache : CacheAvoids (IsBottomTrialQuery leafIndex) cache) :
    Pr{let o ← (simulateQ HashSpec.romImpl (dealerKeyGen (romHash C) >>= fun dealer =>
      bottomSearch (romHash C) dealer leafIndex message)).run' cache}[o = none] ≤ searchFailure :=
  prEvent_run'_romImpl_bind_le (CacheAvoids (IsBottomTrialQuery leafIndex)) _ _ _
    (fun _ hz => cache_eq_none_of_mem_support_run_romImpl (dealerKeyGen_avoids _ _ _) hcache hz)
    fun dealer _ hc => prEvent_otsSign_none dealer.publicParam dealer.seeds .bottom leafIndex message.toArray _ hc

/-- The top search after `KeyGen` fails with probability at most `searchFailure`. -/
theorem prEvent_topSearch_none (leafIndex : LeafIndex) (cache : HashSpec.QueryCache)
    (hcache : CacheAvoids (IsTopTrialQuery leafIndex) cache) :
    Pr{let t ← (simulateQ HashSpec.romImpl (dealerKeyGen (romHash C) >>= fun dealer =>
      topSearch (romHash C) dealer (treeOf leafIndex))).run' cache}[t = none] ≤ searchFailure := by
  refine prEvent_run'_romImpl_bind_le (CacheAvoids (IsTopTrialQuery leafIndex)) _ _ _
    (fun _ hz => cache_eq_none_of_mem_support_run_romImpl (dealerKeyGen_avoids _ _ _) hcache hz)
    fun dealer c hc => ?_
  refine prEvent_run'_romImpl_bind_le (CacheAvoids (IsTopTrialQuery leafIndex)) _ _ _
    (fun _ hz => cache_eq_none_of_mem_support_run_romImpl
      (ofFnInOrder_isQueryBoundP_zero _ _ fun _ => ofFnInOrder_isQueryBoundP_zero _ _ fun _ =>
        chainRow_avoids _ _ _ _ _ _ _) hc hz) fun cpk c' hc' => ?_
  refine prEvent_run'_romImpl_bind_le (CacheAvoids (IsTopTrialQuery leafIndex)) _ _ _
    (fun _ hz => cache_eq_none_of_mem_support_run_romImpl (treeRoot_avoids _ _ _ _ _ _ _) hc' hz)
    fun root c'' hc'' => ?_
  exact prEvent_otsSign_none dealer.publicParam dealer.seeds .top _ root.toArray _ hc''

/-! ## The signing correctness -/

/-- An honest run fails rarely.

The model is the random-oracle model, from each cache with no trial input of the two searches.

There an honest quorum outputs no signature with probability at most `signingFailureBound`. -/
theorem failsRarely (J : C.Quorum) (leafIndex : LeafIndex) (message : Message) (cache : HashSpec.QueryCache)
    (htop : CacheAvoids (IsTopTrialQuery leafIndex) cache) (hbottom : CacheAvoids (IsBottomTrialQuery leafIndex) cache) :
    Pr{let z ← EthLib.Cryptography.SufCma.runIn (romFrom cache)
          (honestRun (scheme C (romHash C)) (romHash C) J leafIndex message)}[z = none] ≤ signingFailureBound := by
  rw [runIn_romFrom, signingFailureBound, two_mul]
  exact (prEvent_honestRun_le J leafIndex message cache).trans ((prEvent_honestSignature_le leafIndex message
    cache).trans (add_le_add (prEvent_topSearch_none leafIndex cache htop)
      (prEvent_bottomSearch_none leafIndex message cache hbottom)))

end Tsig

/-- Signing correctness holds for threshold leanXMSS on each committee. -/
theorem signingCorrectness (C : Committee) : SigningCorrectness C :=
  ⟨Tsig.signsCorrectly C, fun J leafIndex message cache htop hbottom =>
    Tsig.failsRarely J leafIndex message cache htop hbottom⟩

end ThresholdLeanXmss
