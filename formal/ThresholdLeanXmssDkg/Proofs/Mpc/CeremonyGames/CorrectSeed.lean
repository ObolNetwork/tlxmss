module

public import ThresholdLeanXmssDkg.Proofs.Mpc.CeremonyGames.SeedAgree
public import ThresholdLeanXmssDkg.Proofs.Mpc.CeremonyGames.CorrectError

/-!
# The consistent seeds of the flag of the ceremony game

The flag of the ceremony game reads the honest keys before the vote of the seed generation.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open EthLib.Cryptography.Hash.Keccak (digestEquiv Lanes4)
open EthLib.Base (listEquivByteArray)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable Set.monad

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} {E : Type}

/-- Kept keys that differ are keys that differ before the vote. -/
theorem seedsDiffer_of_committed (D : Coalition C) (ok : Bool)
    (keys : C.Party → Option (Tsig.Keys C)) (h : seedsDiffer D (committed ok keys) = true) :
    seedsDiffer D keys = true := by
  cases ok
  · simp [seedsDiffer, committed] at h
  · simpa [committed] using h

private theorem seedPhase_agree_keys (aes : Aes) (D : Coalition C) (A : NetAdversary (StreamWorld HashSpec C) C E)
    (c : HashSpec.QueryCache) (y : A.State × (C.Party → Option (Tsig.Keys C)) × Bool)
    (hc : y ∈ simulateQ (cacheAnswer c) (seedPhase (hiddenHash (romHash C aes) D) D A))
    (hd : seedsDiffer D y.2.1 = true) :
    CacheHasCollision (regionCache SharedKeysCell c) := by
  unfold seedPhase at hc
  rw [simulateQ_bind] at hc
  obtain ⟨st0, -, hc⟩ := mem_setBind.1 hc
  rw [simulateQ_bind, ThresholdLeanXmss.Dkg.simulateQ_executePhase] at hc
  obtain ⟨⟨st1, keys⟩, hphase, hc⟩ := mem_setBind.1 hc
  rw [simulateQ_bind] at hc
  obtain ⟨⟨st2, ok⟩, -, hc⟩ := mem_setBind.1 hc
  rw [simulateQ_pure, mem_setPure] at hc
  rw [hc] at hd
  unfold seedsDiffer at hd
  rw [decide_eq_true_eq] at hd
  obtain ⟨i, j, ki, kj, hi, hj, hki, hkj, hdiff⟩ := hd
  have hki' : keys i = some ki := hki
  have hkj' : keys j = some kj := hkj
  by_cases hij : i = j
  · subst hij
    rw [hki'] at hkj'
    obtain rfl := Option.some.inj hkj'
    rcases hdiff with h | ⟨T, _, _, h⟩ | ⟨h, _⟩ <;> exact absurd rfl h
  obtain ⟨own, inbox, k, shared, der_i, der_j, eq_i, eq_j, rev_i, rev_j, echo⟩ :=
    executePhase_seedGen_pair (hiddenHash (romHash C aes) D) c D A st0 (st1, keys)
      hphase hi hj hij hki' hkj'
  simp only [echoOf, ↓reduceIte, List.cons_append, List.nil_append, List.cons.injEq, and_true] at echo
  subst eq_i eq_j
  rcases hdiff with hpar | ⟨T, hTi, hTj, hseed⟩ | ⟨-, hpair⟩
  · exact absurd (by simp only [keysOf, echo.1]) hpar
  · obtain ⟨v, hv, ev⟩ := shared_cached aes D c (k i) (shared i) der_i.2 j
    obtain ⟨v', hv', ev'⟩ := shared_cached aes D c (k j) (shared j) der_j.2 i
    have same : v = v' := read_digestEquiv_injective (ev.trans (echo.2.symm.trans ev'.symm))
    refine sharedKeys_collision c (fun hL => hseed ?_) hv hv' same
    have mem : T ∈ sharedTerms i j := by
      simp [sharedTerms, Committee.terms, hTi, hTj]
    rw [sharedTerms_comm j i] at hL
    exact (List.map_eq_map_iff.1 hL) T mem
  · obtain ⟨v, hv, ev⟩ := pair_cached aes D c _ (k i) der_i.1 j (Ne.symm hij)
    obtain ⟨v', hv', ev'⟩ := pair_cached aes D c _ (k j) der_j.1 i hij
    rw [pairInput_eq (own i) (own j) (inbox i) (inbox j) (Ne.symm hij) rev_i rev_j, hv'] at hv
    obtain rfl := Option.some.inj hv
    exact absurd (ev.symm.trans ev') hpair

/-- **Honest keys before the vote differ only after a collision of the shared keys.** -/
private theorem seedPhaseCollides_keys (aes : Aes) (D : Coalition C) (net : NetAdversary HashSpec C E)
    (w : World HashSpec C)
    (z : (net.State × (C.Party → Option (Tsig.Keys C)) × Bool) × World HashSpec C)
    (hz : z ∈ support ((simulateQ worldImpl
      (seedPhase (hiddenHash (romHash C aes) D) D (liftNet net))).run w))
    (hd : seedsDiffer D z.1.2.1 = true) : CacheHasCollision (regionCache SharedKeysCell z.2.1) :=
  seedPhase_agree_keys aes D (liftNet net) z.2.1 z.1 (run_cacheAnswer _ w z hz z.2.1 le_rfl) hd

/-- The seed generation and its vote never split the honest operators. -/
private theorem seedPhase_split {ι : Type} {hs : OracleSpec ι} (hash : Hash C (OracleComp (unifSpec + hs)))
    (D : Coalition C) (A : NetAdversary hs C E) :
    ∀ y ∈ support (seedPhase hash D A), split D (committed y.2.2 y.2.1) = false := by
  intro y hy
  unfold seedPhase at hy
  simp only [support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff, exists_prop] at hy
  obtain ⟨_, -, ⟨_, keys⟩, -, ⟨_, ok⟩, hvote, rfl⟩ := hy
  exact voteRound_seed_split D A _ hash keys _ hvote

variable {F : MpcFamily C} in
/-- **The flag after the seed generation.** The state after the seed generation and its vote has
the flag with probability at most `seedGenHashError`, for each network adversary with at most `q`
hash calls in the seed generation and its vote. -/
theorem seedFlag_le (aes : Aes) (Th : HashInput → HashOutput) (D : Coalition C)
    (net : NetAdversary HashSpec C E) (start step q : ℕ) (hq : start + (setupRounds + 1) * step ≤ q)
    (hstart : IsQueryBoundP net.start (IsNetHash HashSpec) start)
    (hstep : ∀ state sent, IsQueryBoundP (net.round state sent) (IsNetHash HashSpec) step)
    {σ α : Type} (state : net.State → σ) (aux : α) :
    Pr{let z ← (simulateQ worldImpl
        (seedPhase (hiddenHash (romHash C aes) D) D (liftNet net))).run' (baseCache Th, ∅)}[
        (seedGenState (F := F) D (state z.1) z.2.1 z.2.2 aux).flag = true] ≤
      ENNReal.ofReal (seedGenHashError C q) := by
  have adds := adds_simulateQ_worldImpl sharedKeysCell_card _ _ (seedPhase_bound aes D net start step
    hstart hstep)
  have empty : ∀ b, SharedKeysCell b →
      (baseCache Th, (∅ : (StreamInput C →ₒ Bit).QueryCache)).1 b = none := by
    rintro _ ⟨keys, rfl⟩
    exact baseCache_setupBytes (C := C) Th (.sharedKeys .seedGen keys)
  have birthday := collision_le_of_adds adds _ empty
  have count : (start + (setupRounds + 1) * step + C.n * C.n) ^ 2 ≤ (q + seedGenSecrets C) ^ 2 :=
    Nat.pow_le_pow_left ((Nat.add_le_add_right hq _).trans (sharedKeysCount_le q)) 2
  rw [StateT.run'_eq, prEvent_map]
  refine (prEvent_mono_of_support _ _ _ fun z hz hd => ?_).trans
    (birthday.trans ((birthdaySum_zero_le_ofReal _).trans (ENNReal.ofReal_le_ofReal ?_)))
  · have nosplit := seedPhase_split _ D (liftNet net) z.1
      (mem_support_of_mem_support_simulateQ_run worldImpl _ _ hz)
    simp only [seedGenState, nosplit, Bool.or_false] at hd
    exact seedPhaseCollides_keys aes D net _ z hz hd
  · unfold seedGenHashError
    gcongr

end ThresholdLeanXmss.Mpc
