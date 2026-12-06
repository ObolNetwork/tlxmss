module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.EchoTrace

/-!
# A miss requires a collision at distinct shared-key inputs

The first honest operator supplies the parameter, the first honest holder supplies a known term, and
a pair with a corrupt operator is programmed at the honest operator's own view.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing.Echo

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable Set.monad
attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS sampleSeeds samplePairKeys

variable {C : Committee} {E : Type} (aes : Aes) (D : Coalition C)

private theorem pairHit_of_split {c : HashSpec.QueryCache} {view : C.Party → C.Party → Parts C}
    {i j : C.Party} {k k' : RawKeys C} {sh sh' : List Seed}
    (hi : Computed aes D c view i k sh) (hj : Computed aes D c view j k' sh')
    (he : sh'.getD i.val zeroSeed = sh.getD j.val zeroSeed)
    {T : C.Term} (hiT : i ∈ C.holders T) (hjT : j ∈ C.holders T) (hne : k'.2.1 T ≠ k.2.1 T) :
    PairHit view i j c := by
  have ei := input_eq hi.1 j
  have ej := input_eq hj.1 i
  obtain ⟨v, hvi, hsi⟩ := shared_cached aes D c k sh hi.2 j
  obtain ⟨v', hvj, hsj⟩ := shared_cached aes D c k' sh' hj.2 i
  have ev : v' = v := coupleOpen_seedOfOutput_injective (hsj.trans (he.trans hsi.symm))
  refine ⟨fun e => ?_, ⟨v, ei ▸ hvi, ej ▸ ev ▸ hvj⟩, fun T hT => ?_⟩
  · rw [ei, ej, sharedTerms_comm j i] at e
    have hT : T ∈ sharedTerms i j := by simp [sharedTerms, Committee.terms, hiT, hjT]
    exact hne (List.map_eq_map_iff.1 (sharedKeysBytes_inj e).2 T hT).symm
  · have h := (of_decide_eq_true (List.mem_filter.1 hT).2 : i ∈ C.holders T ∧ j ∈ C.holders T)
    obtain ⟨a, ha, -⟩ := term_cached aes D c (view i) k hi.1 h.1
    obtain ⟨b, hb, -⟩ := term_cached aes D c (view j) k' hj.1 h.2
    simp [termInput, ha, hb]

/-- An honest operator that keeps keys inconsistent with the dealer after the echo checks needs
equal hashes of distinct lists of held seeds. -/
theorem hit_of_miss {c : HashSpec.QueryCache} (view : C.Party → C.Party → Parts C)
    (dealer : Tsig.Dealer C) (high : Seed) (held : C.Party → Option (Tsig.Keys C))
    (hprog : ∀ p ∈ programCells D dealer.publicParam (coalitionKeys D dealer) high view,
      c p.1 = some (outputOfSeed p.2))
    (hcmp : ∀ i, i ∉ D.1 → ∀ out, held i = some out → ∃ k sh,
      Computed aes D c view i k sh ∧ out = keysOf k ∧ ∀ j, j ∉ D.1 → ∃ k' sh',
        Computed aes D c view j k' sh' ∧ k'.1 = k.1 ∧ sh'.getD i.val zeroSeed = sh.getD j.val zeroSeed)
    (hmiss : SetupMissesOf D dealer.publicParam (coalitionKeys D dealer) held) : Hit D view c := by
  obtain ⟨i, out, hi, ho, hm⟩ := hmiss
  obtain ⟨k, sh, hk, rfl, hothers⟩ := hcmp i hi out ho
  rcases hm with hp | ⟨j, hj, ⟨T, hiT, hjT, ht⟩ | hpair⟩
  · let j := coupleProgrammedFirstHonest D Finset.univ
    have hj := firstHonest_spec D Finset.univ ⟨i, hi, Finset.mem_univ _⟩
    obtain ⟨k', sh', hk', he, -⟩ := hothers j hj.2
    obtain ⟨v, hv, hseed⟩ := parameter_cached aes D c _ _ hk'.1
    have hparam := hprog _ List.mem_cons_self
    change c (deriveBytes .seedGen .parameter (C.parties.map fun x => (view j x).parameter)) =
        some (outputOfSeed ⟨dealer.publicParam.lo, dealer.publicParam.hi, high.w2, high.w3⟩) at hparam
    rw [hparam] at hv
    change seedOfOutput v = k'.1 at hseed
    rw [← Option.some.inj hv, seed_read] at hseed
    apply False.elim (hp ?_)
    change halfOf 0 k.1 = dealer.publicParam
    rw [← he, ← hseed]
    rfl
  · let a := coupleProgrammedFirstHonest D (C.holders T)
    obtain ⟨haT, ha⟩ := firstHonest_spec D (C.holders T) ⟨i, hi, hiT⟩
    obtain ⟨k', sh', hk', -, he⟩ := hothers a ha
    have hc := hprog _ (term_mem D dealer high view T hj hjT)
    have hv := termSeed_eq hk'.1 haT
    change termSeed c view a T = k'.2.1 T at hv
    change c (termInput view a T) = _ at hc
    simp only [termSeed, hc, Option.map_some, Option.getD_some, seed_read] at hv
    refine ⟨i, hi, a, ha, pairHit_of_split aes D hk hk' he hiT haT (fun eq => ht ?_)⟩
    change (coalitionKeys D dealer j).map (·.seed T) = some (k.2.1 T)
    simp [coalitionKeys, hj, Tsig.Dealer.keys, hjT, hv.trans eq]
  · have hij : j ≠ i := fun e => hi (e ▸ hj)
    obtain ⟨v, hv, he⟩ := pair_cached aes D c _ _ hk.1 j hij
    have hc := hprog _ (pair_mem D dealer high view hi hj)
    rw [hc] at hv
    change seedOfOutput v = k.2.2 j at he
    rw [← Option.some.inj hv, seed_read] at he
    apply False.elim (hpair ?_)
    simpa [coalitionKeys, hj, keysOf] using he

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing.Echo
