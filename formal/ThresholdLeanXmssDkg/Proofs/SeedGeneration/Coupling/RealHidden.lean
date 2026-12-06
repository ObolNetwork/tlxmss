module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.RealPrefix

/-!
# The fresh hidden values of the dealt game are the hidden values of the drawn dealer

After the common prefix, the dealt game draws fresh seeds and pair keys for the hidden terms and the
hidden pairs.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal
open EthLib.Cryptography.SufCma (runIn)

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS sampleSeeds samplePairKeys

variable {C : Committee} {E : Type}

/-- Two continuations with equal `accepts` at each output and each cache give equal `accepts`. -/
theorem accepts_bind_eq_of_eq {α : Type} (cache : HashSpec.QueryCache)
    (pre : OracleComp (unifSpec + HashSpec) α) (k₁ k₂ : α → OracleComp (unifSpec + HashSpec) Bool)
    (h : ∀ x cache, accepts cache (k₁ x) = accepts cache (k₂ x)) :
    accepts cache (pre >>= k₁) = accepts cache (pre >>= k₂) := by
  have hfin : ∀ {γ : Type} (mx : ProbComp γ) (q : γ → Prop), Pr{let x ← mx}[q x] ≠ ⊤ := fun mx q =>
    ne_top_of_le_ne_top one_ne_top (prEvent_le_one _)
  have hk : ∀ z : α × HashSpec.QueryCache,
      Pr{let b ← (simulateQ HashSpec.romImpl (k₁ z.1)).run' z.2}[b = true] =
        Pr{let b ← (simulateQ HashSpec.romImpl (k₂ z.1)).run' z.2}[b = true] := fun z =>
    (ENNReal.toReal_eq_toReal_iff' (hfin _ _) (hfin _ _)).1 (h z.1 z.2)
  unfold accepts
  rw [runIn_lazyFrom_bind, runIn_lazyFrom_bind, prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
  simp only [hk]

/-- Two computations of the lazy random oracle run in either order. -/
theorem accepts_bind_swap {α β : Type} (cache : HashSpec.QueryCache)
    (X : OracleComp (unifSpec + HashSpec) α) (Y : OracleComp (unifSpec + HashSpec) β)
    (W : α → β → OracleComp (unifSpec + HashSpec) Bool) :
    accepts cache (X >>= fun a => Y >>= fun b => W a b) =
      accepts cache (Y >>= fun b => X >>= fun a => W a b) := by
  have h := Tsig.prEvent_comm (pure ()) (fun _ => X) (fun _ => Y) (fun _ a b => W a b) cache
    (· = true)
  simp only [pure_bind] at h
  unfold accepts
  exact congrArg ENNReal.toReal h

/-- A computation in one branch of a test that gives `false` in the other branch can run first. -/
private theorem accepts_ite_bind {α : Type} (cache : HashSpec.QueryCache) (p : Prop) [Decidable p]
    (X : OracleComp (unifSpec + HashSpec) α) (k : α → OracleComp (unifSpec + HashSpec) Bool) :
    accepts cache (if p then X >>= k else pure false) =
      accepts cache (X >>= fun a => if p then k a else pure false) := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte]
  · simp only [hp, ↓reduceIte]
    unfold accepts
    rw [runIn_lazyFrom_bind, runIn_lazyFrom_eq]
    simp

/-- `runIn` of the lazy random oracle on a lifted coin and a rest draws the coin first. -/
private theorem runIn_lazyFrom_liftM_bind {α β : Type} (cache : HashSpec.QueryCache) (u : ProbComp α)
    (k : α → OracleComp (unifSpec + HashSpec) β) :
    runIn (lazyFrom cache) ((liftM u : OracleComp (unifSpec + HashSpec) α) >>= k) =
      u >>= fun x => runIn (lazyFrom cache) (k x) := by
  simp only [runIn_lazyFrom_eq]
  rw [simulateQ_bind, roSim.run'_liftM_bind]

/-- The merge of two independent uniform tables, with the first table on the cells of `P`, is
uniform. -/
private theorem uniform_merge_evalDistEq {D R : Type} [SampleableType (D → R)] (P : D → Prop)
    [DecidablePred P] :
    ($ᵗ (D → R) >>= fun a => $ᵗ (D → R) >>= fun b =>
      (pure (fun d => if P d then a d else b d) : ProbComp (D → R))) =ᵈ
      ($ᵗ (D → R) : ProbComp (D → R)) := by
  let σ : (D → R) × (D → R) → (D → R) × (D → R) := fun z =>
    (fun d => if P d then z.1 d else z.2 d, fun d => if P d then z.2 d else z.1 d)
  have hσ : Function.Involutive σ := by
    rintro ⟨a, b⟩
    refine Prod.ext (funext fun d => ?_) (funext fun d => ?_) <;> simp only [σ] <;> split_ifs <;> rfl
  refine EvalDistEq.of_forall_prEvent_eq fun q => ?_
  have h := prEvent_uniformSample_fst_of_involutive σ hσ q
  simpa only [prEvent_norm, bind_assoc, pure_bind, σ] using h

section Merge

variable (D : Coalition C)

/-- The term seeds of `s` on the terms of the coalition and of `f` on the hidden terms. -/
private def mergeTerms (s f : C.Term → BitVec 256) : C.Term → BitVec 256 :=
  fun T => if KnownTo D.1 T then s T else f T

/-- The pair keys of `pk` on the pairs with a corrupt operator and of `g` on the hidden pairs. -/
private def mergePairs (pk g : C.Pair → BitVec 256) : C.Pair → BitVec 256 :=
  fun p => if ¬ Hidden D (.pair p) then pk p else g p

/-- The dealer of the draws `pp`, `s` and `pk`, as `programmedPrefix` builds it. -/
private def drawnDealer (pp : BitVec 128) (s : C.Term → BitVec 256) (pk : C.Pair → BitVec 256) :
    Tsig.Dealer C :=
  ⟨Tsig.lanes2 pp, fun T => Tsig.lanes4 (s T), fun p => Tsig.lanes4 (pk p), zeroTop⟩

/-- The keys of the coalition read no hidden value of the dealer. -/
private theorem coalitionKeys_merge (pp : BitVec 128) (s f : C.Term → BitVec 256)
    (pk g : C.Pair → BitVec 256) :
    coalitionKeys D (drawnDealer pp (mergeTerms D s f) (mergePairs D pk g)) =
      coalitionKeys D (drawnDealer pp s pk) := by
  funext j
  unfold coalitionKeys
  split_ifs with hj
  · simp only [Tsig.Dealer.keys, drawnDealer, mergeTerms, mergePairs, Option.some.injEq]
    congr 1
    · funext T
      by_cases hT : j ∈ C.holders T
      · simp [hT, show KnownTo D.1 T from ⟨j, hj, hT⟩]
      · simp [hT]
    · funext i
      by_cases hi : i = j
      · simp [hi]
      · have hh : ¬ Hidden D (.pair (C.pairOf j i (Ne.symm hi))) := by
          unfold Hidden Committee.pairOf
          split_ifs <;> simp [hj]
        simp [hi, hh]
  · rfl

/-- The dealt seeds read no seed of a term of the coalition. -/
private theorem dealtSeeds_merge (keys : C.Party → Option (Tsig.Keys C)) (s f : C.Term → BitVec 256) :
    dealtSeeds D keys (fun T => Tsig.lanes4 (mergeTerms D s f T)) =
      dealtSeeds D keys (fun T => Tsig.lanes4 (f T)) := by
  funext T
  unfold dealtSeeds mergeTerms
  split_ifs with h <;> simp [h]

/-- The dealt pair keys read no pair key of a pair with a corrupt operator. -/
private theorem dealtPairs_merge (keys : C.Party → Option (Tsig.Keys C)) (pk g : C.Pair → BitVec 256) :
    dealtPairs D keys (fun p => Tsig.lanes4 (mergePairs D pk g p)) =
      dealtPairs D keys (fun p => Tsig.lanes4 (g p)) := by
  funext p
  unfold dealtPairs mergePairs
  split_ifs with h <;> simp [h]

end Merge

section Game

variable [Field E] [Algebra Bit E]
variable (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E) (circuits : RowCircuits)
  (settings : Settings) (ceremonies : ℕ)

/-- The emulated seed generation of the forger with the parameter `param` and the keys `coalition`
of the coalition, the vote of each honest operator on its own parameter, and the rest `rest`. -/
private def emulatedVoteThen {β : Type} (D : Coalition C) (A : DkgForger HashSpec C E) (param : PublicParam)
    (coalition : C.Party → Option (Tsig.Keys C))
    (rest : A.net.State × (C.Party → Option (Tsig.Keys C)) × Bool → TableState C →
      OracleComp (unifSpec + HashSpec) β) :
    OracleComp (unifSpec + HashSpec) β := do
  let x ← (do
    let state ← (byteWorld (C := C) aes).roles.adversary (liftNet A.net).start
    seedGenEmulation (byteWorld aes) D param coalition (liftNet A.net) state).run ⟨∅, ∅, ∅, [], []⟩
  let r ← (voteRound (byteWorld (C := C) aes).roles D (liftNet A.net) x.1.1 fun i =>
    (x.1.2 i).map fun k => ((byteWorld (C := C) aes).emulatedHash D).voteSeed k.publicParam).run x.2
  rest (r.1.1, x.1.2, r.1.2) r.2

/-- The rest of the dealt game at a start of the hybrid with the hidden seeds `seeds` and the hidden
pair keys `pairs`. -/
private def restOn (test : ForgeryTest C) (D : Coalition C) (A : DkgForger HashSpec C E)
    (seeds : C.Term → Seed) (pairs : C.Pair → Seed)
    (z : A.net.State × (C.Party → Option (Tsig.Keys C)) × Bool) (table : TableState C) :
    OracleComp (unifSpec + HashSpec) Bool :=
  if HybridStarts D z then
    dealtRestWith aes K circuits settings ceremonies test D A (gameParam D z.2.1)
      (dealtSeeds D z.2.1 seeds) (dealtPairs D z.2.1 pairs) z table
  else pure false

/-- The rest after the prefix with the vote on the own parameter and, at a start of the hybrid, the
dealt dealer of the keys with the hidden values of the drawn dealer. -/
private def programmedRestHidden (test : ForgeryTest C) (D : Coalition C) (A : DkgForger HashSpec C E) :=
  programmedRest aes K circuits settings ceremonies test D A (fun _ k => k.publicParam)
    fun dealer keys => (gameParam D keys, dealtSeeds D keys dealer.seeds,
      dealtPairs D keys dealer.pairKeys)

private theorem prefix_bind_dealt_eq (test : ForgeryTest C) (D : Coalition C) (A : DkgForger HashSpec C E) :
    programmedPrefix aes D A >>= programmedRestDealt aes K circuits settings ceremonies test D A =
      (liftM ($ᵗ BitVec 128 : ProbComp _) : OracleComp (unifSpec + HashSpec) _) >>= fun pp =>
      (liftM ($ᵗ (C.Term → BitVec 256) : ProbComp _) : OracleComp (unifSpec + HashSpec) _) >>= fun s =>
      (liftM ($ᵗ (C.Pair → BitVec 256) : ProbComp _) : OracleComp (unifSpec + HashSpec) _) >>= fun pk =>
      emulatedVoteThen aes D A (Tsig.lanes2 pp) (coalitionKeys D (drawnDealer pp s pk))
        (dealtTopRestTest aes K circuits settings ceremonies test D A) := by
  unfold programmedPrefix programmedRestDealt emulatedVoteThen drawnDealer
  simp only [bind_assoc]
  refine bind_congr fun pp => bind_congr fun s => bind_congr fun pk => ?_
  erw [bind_assoc]
  refine bind_congr fun r => ?_
  erw [pure_bind]

private theorem prefix_bind_hidden_eq (test : ForgeryTest C) (D : Coalition C) (A : DkgForger HashSpec C E) :
    programmedPrefix aes D A >>= programmedRestHidden aes K circuits settings ceremonies test D A =
      (liftM ($ᵗ BitVec 128 : ProbComp _) : OracleComp (unifSpec + HashSpec) _) >>= fun pp =>
      (liftM ($ᵗ (C.Term → BitVec 256) : ProbComp _) : OracleComp (unifSpec + HashSpec) _) >>= fun s =>
      (liftM ($ᵗ (C.Pair → BitVec 256) : ProbComp _) : OracleComp (unifSpec + HashSpec) _) >>= fun pk =>
      emulatedVoteThen aes D A (Tsig.lanes2 pp) (coalitionKeys D (drawnDealer pp s pk))
        (restOn aes K circuits settings ceremonies test D A (fun T => Tsig.lanes4 (s T))
          (fun p => Tsig.lanes4 (pk p))) := by
  unfold programmedPrefix programmedRestHidden programmedRest emulatedVoteThen drawnDealer restOn
  simp only [bind_assoc]
  refine bind_congr fun pp => bind_congr fun s => bind_congr fun pk => ?_
  erw [bind_assoc]
  refine bind_congr fun r => ?_
  erw [pure_bind]

omit [Field E] [Algebra Bit E] in
private theorem accepts_emulatedVoteThen_congr (D : Coalition C) (A : DkgForger HashSpec C E)
    (param : PublicParam) (coalition : C.Party → Option (Tsig.Keys C))
    (rest rest' : A.net.State × (C.Party → Option (Tsig.Keys C)) × Bool → TableState C →
      OracleComp (unifSpec + HashSpec) Bool)
    (h : ∀ z table cache, accepts cache (rest z table) = accepts cache (rest' z table))
    (cache : HashSpec.QueryCache) :
    accepts cache (emulatedVoteThen aes D A param coalition rest) =
      accepts cache (emulatedVoteThen aes D A param coalition rest') := by
  unfold emulatedVoteThen
  exact accepts_bind_eq_of_eq _ _ _ _ fun x _ =>
    accepts_bind_eq_of_eq _ _ _ _ fun r cache => h _ _ cache

/-- The fresh draws of the dealt rest move out of the test of the start of the hybrid. -/
private theorem accepts_dealtTopRestTest (test : ForgeryTest C) (D : Coalition C)
    (A : DkgForger HashSpec C E) (z : A.net.State × (C.Party → Option (Tsig.Keys C)) × Bool)
    (table : TableState C) (cache : HashSpec.QueryCache) :
    accepts cache (dealtTopRestTest aes K circuits settings ceremonies test D A z table) =
      accepts cache ((liftM (sampleSeeds (C := C)) : OracleComp (unifSpec + HashSpec) _) >>= fun f =>
        (liftM (samplePairKeys (C := C)) : OracleComp (unifSpec + HashSpec) _) >>= fun g =>
        restOn aes K circuits settings ceremonies test D A f g z table) := by
  rw [dealtTopRestTest_eq_with, liftComp_eq_liftM, liftComp_eq_liftM, accepts_ite_bind]
  refine accepts_bind_eq_of_eq _ _ _ _ fun f cache => ?_
  rw [accepts_ite_bind]
  rfl

/-- The fresh draws of the dealt rest move before the emulated seed generation. -/
private theorem accepts_emulatedVoteThen_draws (test : ForgeryTest C) (D : Coalition C)
    (A : DkgForger HashSpec C E) (param : PublicParam) (coalition : C.Party → Option (Tsig.Keys C))
    (cache : HashSpec.QueryCache) :
    accepts cache (emulatedVoteThen aes D A param coalition
        (dealtTopRestTest aes K circuits settings ceremonies test D A)) =
      accepts cache ((liftM (sampleSeeds (C := C)) : OracleComp (unifSpec + HashSpec) _) >>= fun f =>
        (liftM (samplePairKeys (C := C)) : OracleComp (unifSpec + HashSpec) _) >>= fun g =>
        emulatedVoteThen aes D A param coalition
          (restOn aes K circuits settings ceremonies test D A f g)) := by
  let X : OracleComp (unifSpec + HashSpec) ((C.Term → Seed) × (C.Pair → Seed)) :=
    (liftM (sampleSeeds (C := C)) : OracleComp (unifSpec + HashSpec) _) >>= fun f =>
      (liftM (samplePairKeys (C := C)) : OracleComp (unifSpec + HashSpec) _) >>= fun g => pure (f, g)
  let Y : OracleComp (unifSpec + HashSpec)
      ((A.net.State × (C.Party → Option (Tsig.Keys C)) × Bool) × TableState C) :=
    emulatedVoteThen aes D A param coalition fun z table => pure (z, table)
  rw [accepts_emulatedVoteThen_congr aes D A param coalition _ _
    (fun z table cache => accepts_dealtTopRestTest aes K circuits settings ceremonies test D A z
      table cache)]
  have hl : emulatedVoteThen aes D A param coalition (fun z table =>
        (liftM (sampleSeeds (C := C)) : OracleComp (unifSpec + HashSpec) _) >>= fun f =>
        (liftM (samplePairKeys (C := C)) : OracleComp (unifSpec + HashSpec) _) >>= fun g =>
        restOn aes K circuits settings ceremonies test D A f g z table) =
      Y >>= fun y => X >>= fun fg =>
        restOn aes K circuits settings ceremonies test D A fg.1 fg.2 y.1 y.2 := by
    simp only [X, Y, emulatedVoteThen, bind_assoc, pure_bind]
  have hr : ((liftM (sampleSeeds (C := C)) : OracleComp (unifSpec + HashSpec) _) >>= fun f =>
        (liftM (samplePairKeys (C := C)) : OracleComp (unifSpec + HashSpec) _) >>= fun g =>
        emulatedVoteThen aes D A param coalition
          (restOn aes K circuits settings ceremonies test D A f g)) =
      X >>= fun fg => Y >>= fun y =>
        restOn aes K circuits settings ceremonies test D A fg.1 fg.2 y.1 y.2 := by
    simp only [X, Y, emulatedVoteThen, bind_assoc, pure_bind]
  rw [hl, hr]
  exact (accepts_bind_swap cache X Y _).symm

/-- A continuation that takes coalition values from one independent uniform draw and hidden
values from another has the law of the continuation on one draw. -/
private theorem merge_draws_evalDistEq {β : Type} (D : Coalition C)
    (Q : (C.Term → BitVec 256) → (C.Pair → BitVec 256) → ProbComp β)
    (L : (C.Term → BitVec 256) → (C.Pair → BitVec 256) → (C.Term → BitVec 256) →
      (C.Pair → BitVec 256) → ProbComp β)
    (h : ∀ s pk f g, L s pk f g = Q (mergeTerms D s f) (mergePairs D pk g)) :
    ($ᵗ (C.Term → BitVec 256) >>= fun s => $ᵗ (C.Pair → BitVec 256) >>= fun pk =>
        $ᵗ (C.Term → BitVec 256) >>= fun f => $ᵗ (C.Pair → BitVec 256) >>= fun g => L s pk f g) =ᵈ
      ($ᵗ (C.Term → BitVec 256) >>= fun s => $ᵗ (C.Pair → BitVec 256) >>= fun pk => Q s pk) := by
  have hterms := uniform_merge_evalDistEq (D := C.Term) (R := BitVec 256) (KnownTo D.1)
  have hpairs := uniform_merge_evalDistEq (D := C.Pair) (R := BitVec 256)
    (fun p => ¬ Hidden D (.pair p))
  simp only [h]
  calc ($ᵗ (C.Term → BitVec 256) >>= fun s => $ᵗ (C.Pair → BitVec 256) >>= fun pk =>
        $ᵗ (C.Term → BitVec 256) >>= fun f => $ᵗ (C.Pair → BitVec 256) >>= fun g =>
          Q (mergeTerms D s f) (mergePairs D pk g))
      =ᵈ ($ᵗ (C.Term → BitVec 256) >>= fun s => $ᵗ (C.Term → BitVec 256) >>= fun f =>
        $ᵗ (C.Pair → BitVec 256) >>= fun pk => $ᵗ (C.Pair → BitVec 256) >>= fun g =>
          Q (mergeTerms D s f) (mergePairs D pk g)) :=
        EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_bind_swap _ _ _
    _ = (($ᵗ (C.Term → BitVec 256) >>= fun s => $ᵗ (C.Term → BitVec 256) >>= fun f =>
          (pure (fun T => if KnownTo D.1 T then s T else f T) : ProbComp _)) >>= fun s' =>
        ($ᵗ (C.Pair → BitVec 256) >>= fun pk => $ᵗ (C.Pair → BitVec 256) >>= fun g =>
          (pure (fun p => if ¬ Hidden D (.pair p) then pk p else g p) : ProbComp _)) >>= fun pk' =>
          Q s' pk') := by
        simp only [bind_assoc, pure_bind]
        rfl
    _ =ᵈ ($ᵗ (C.Term → BitVec 256) >>= fun s' => $ᵗ (C.Pair → BitVec 256) >>= fun pk' => Q s' pk') :=
        (hterms.bind_left _).trans (EvalDistEq.bind_right _ fun _ => hpairs.bind_left _)

/-- The fresh draws of the dealt rest move before the emulated seed generation, under the draws of
the dealer. -/
private theorem accepts_prefix_draws (test : ForgeryTest C) (D : Coalition C) (A : DkgForger HashSpec C E)
    (cache : HashSpec.QueryCache) :
    accepts cache
      ((liftM ($ᵗ BitVec 128 : ProbComp _) : OracleComp (unifSpec + HashSpec) _) >>= fun pp =>
      (liftM ($ᵗ (C.Term → BitVec 256) : ProbComp _) : OracleComp (unifSpec + HashSpec) _) >>= fun s =>
      (liftM ($ᵗ (C.Pair → BitVec 256) : ProbComp _) : OracleComp (unifSpec + HashSpec) _) >>= fun pk =>
      emulatedVoteThen aes D A (Tsig.lanes2 pp) (coalitionKeys D (drawnDealer pp s pk))
        (dealtTopRestTest aes K circuits settings ceremonies test D A)) =
    accepts cache
      ((liftM ($ᵗ BitVec 128 : ProbComp _) : OracleComp (unifSpec + HashSpec) _) >>= fun pp =>
      (liftM ($ᵗ (C.Term → BitVec 256) : ProbComp _) : OracleComp (unifSpec + HashSpec) _) >>= fun s =>
      (liftM ($ᵗ (C.Pair → BitVec 256) : ProbComp _) : OracleComp (unifSpec + HashSpec) _) >>= fun pk =>
      (liftM (sampleSeeds (C := C)) : OracleComp (unifSpec + HashSpec) _) >>= fun f =>
      (liftM (samplePairKeys (C := C)) : OracleComp (unifSpec + HashSpec) _) >>= fun g =>
      emulatedVoteThen aes D A (Tsig.lanes2 pp) (coalitionKeys D (drawnDealer pp s pk))
        (restOn aes K circuits settings ceremonies test D A f g)) :=
  accepts_bind_eq_of_eq _ _ _ _ fun _ _ => accepts_bind_eq_of_eq _ _ _ _ fun _ _ =>
    accepts_bind_eq_of_eq _ _ _ _ fun _ cache =>
      accepts_emulatedVoteThen_draws aes K circuits settings ceremonies test D A _ _ cache

/-- After the prefix, the rest with fresh hidden seeds and hidden pair keys accepts as often as
the rest with the hidden values of the drawn dealer. The prefix reads only the keys of the
coalition. -/
private theorem prefixedFreshIsHidden (test : ForgeryTest C) (D : Coalition C) (A : DkgForger HashSpec C E)
    (cache : HashSpec.QueryCache) :
    accepts cache (programmedPrefix aes D A >>=
        programmedRestDealt aes K circuits settings ceremonies test D A) =
      accepts cache (programmedPrefix aes D A >>=
        programmedRestHidden aes K circuits settings ceremonies test D A) := by
  rw [prefix_bind_dealt_eq, prefix_bind_hidden_eq, accepts_prefix_draws]
  unfold accepts
  simp only [runIn_lazyFrom_liftM_bind]
  refine congrArg ENNReal.toReal (EvalDistEq.prEvent_eq ?_ _)
  refine EvalDistEq.bind_right _ fun pp => ?_
  unfold sampleSeeds samplePairKeys
  simp only [bind_map_left]
  refine merge_draws_evalDistEq D
    (fun s pk => runIn (lazyFrom cache)
      (emulatedVoteThen aes D A (Tsig.lanes2 pp) (coalitionKeys D (drawnDealer pp s pk))
        (restOn aes K circuits settings ceremonies test D A (fun T => Tsig.lanes4 (s T))
          (fun p => Tsig.lanes4 (pk p)))))
    (fun s pk f g => runIn (lazyFrom cache)
      (emulatedVoteThen aes D A (Tsig.lanes2 pp) (coalitionKeys D (drawnDealer pp s pk))
        (restOn aes K circuits settings ceremonies test D A (fun T => Tsig.lanes4 (f T))
          (fun p => Tsig.lanes4 (g p))))) fun s pk f g => ?_
  simp only [coalitionKeys_merge]
  unfold restOn
  simp only [dealtSeeds_merge, dealtPairs_merge]

/-- **Independence from corrupt pair keys**. The continuation has equal acceptance from each
cache for pair-key tables that differ only on pairs of corrupt operators. -/
def CorruptPairsUnread : Prop :=
  ∀ (test : ForgeryTest C), TestIgnoresPairs test → TestIgnoresLoggedPairs test →
    ∀ (D : Coalition C) (A : DkgForger HashSpec C E) (param : PublicParam) (seeds : C.Term → Seed)
      (pairs pairs' : C.Pair → Seed),
    (∀ p : C.Pair, ¬ (p.1.1 ∈ D.1 ∧ p.1.2 ∈ D.1) → pairs p = pairs' p) →
    ∀ (z : A.net.State × (C.Party → Option (Tsig.Keys C)) × Bool) (table : TableState C)
      (cache : HashSpec.QueryCache),
      accepts cache (dealtRestWith aes K circuits settings ceremonies test D A param seeds pairs z
          table) =
        accepts cache (dealtRestWith aes K circuits settings ceremonies test D A param seeds pairs' z
          table)

omit [Field E] [Algebra Bit E] in
/-- The dealt pair keys on the pair keys of the dealer and `dealtPairsOf` differ only at pairs of
two corrupt operators. -/
private theorem dealtPairs_eq_dealtPairsOf (D : Coalition C) (keys : C.Party → Option (Tsig.Keys C))
    (dealer : Tsig.Dealer C) (p : C.Pair) (hp : ¬ (p.1.1 ∈ D.1 ∧ p.1.2 ∈ D.1)) :
    dealtPairs D keys dealer.pairKeys p = dealtPairsOf D keys dealer p := by
  unfold dealtPairs dealtPairsOf Hidden
  by_cases h1 : p.1.1 ∈ D.1 <;> by_cases h2 : p.1.2 ∈ D.1 <;> simp_all

/-- `PrefixedFreshIsDrawn` from the unread pair keys of two corrupt operators. -/
theorem prefixedFreshIsDrawn_of_unread
    (unread : CorruptPairsUnread aes K circuits settings ceremonies) :
    PrefixedFreshIsDrawn aes Th K circuits settings ceremonies := by
  intro test hpairs hlog D A
  rw [prefixedFreshIsHidden]
  refine le_of_eq (accepts_bind_eq_of_eq _ _ _ _ fun x _ => ?_)
  unfold programmedRestHidden programmedRestLeft programmedRest
  refine accepts_bind_eq_of_eq _ _ _ _ fun r cache => ?_
  split_ifs
  · exact unread test hpairs hlog D A _ _ _ _ (dealtPairs_eq_dealtPairsOf D _ x.1) _ _ cache
  · rfl

end Game

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing
