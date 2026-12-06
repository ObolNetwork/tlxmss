module

public import ThresholdLeanXmssDkg.Proofs.Dealer.HybridNatural

/-!
# The keys of the dealer at the start of the ceremonies

Keys whose honest entries are `keysOn` of a parameter, seeds and pair keys are the keys of the
dealer of these values (`dealerKeys_of_keysOn`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

variable {C : Committee} (D : Coalition C)

/-- The state of the operators of the dealer with the parameter `param`, the seeds `seeds`, the
pair keys `pairs` and the top tree `top`, with the coalition `D` and no request. -/
def keysDealerState (param : PublicParam) (seeds : C.Term → Seed) (pairs : C.Pair → Seed)
    (top : GenTree) : Tsig.SignerState C :=
  ⟨⟨param, seeds, pairs, top.toTop⟩, D.1, fun _ => none, fun _ => none⟩

variable {D}

private theorem find?_honest (p : C.Party → Bool)
    (hp : ∀ i, p i = true → i ∉ D.1) (j : C.Party) (hj : p j = true) :
    ∃ i, C.parties.find? p = some i ∧ i ∉ D.1 := by
  cases h : C.parties.find? p with
  | none =>
    rw [List.find?_eq_none] at h
    exact absurd hj (by simpa using h j (by simp [Committee.parties]))
  | some i => exact ⟨i, rfl, hp i (List.find?_some h)⟩

/-- Keys whose honest entries are `keysOn param seeds pairs` meet `DealerKeys` with the dealer
of these values, at each top tree. -/
private theorem dealerKeys_of_keysOn {keys : C.Party → Option (Tsig.Keys C)} {param : PublicParam}
    {seeds : C.Term → Seed} {pairs : C.Pair → Seed}
    (hkeys : ∀ i, i ∉ D.1 → keys i = some (keysOn param seeds pairs i)) (top : GenTree) :
    DealerKeys D keys (keysDealerState D param seeds pairs top) top := by
  obtain ⟨j, hj⟩ := exists_honest D
  have hparam : ∀ i, i ∉ D.1 → (keys i).map (·.publicParam) = some param := fun i hi => by
    rw [hkeys i hi]
    rfl
  refine ⟨fun i hi => hkeys i hi, rfl, ?_, ?_, fun kept => ?_, rfl⟩
  · funext T
    obtain ⟨h, hh, hhT⟩ := exists_honest_holder D T
    obtain ⟨i, hi, hiD⟩ := find?_honest
      (fun i => decide (i ∈ C.holders T ∧ i ∉ D.1 ∧ (keys i).isSome = true))
      (fun i hp => by simp only [decide_eq_true_eq] at hp; exact hp.2.1) h
      (by simp [hh, hhT, hkeys h hh])
    have hiT := List.find?_some hi
    simp only [decide_eq_true_eq] at hiT
    unfold gameSeeds
    rw [hi]
    simp [hkeys i hiD, keysOn, hiT.1, keysDealerState]
  · obtain ⟨i, hi, hiD⟩ := find?_honest (fun i => decide (i ∉ D.1 ∧ (keys i).isSome = true))
      (fun i hp => by simp only [decide_eq_true_eq] at hp; exact hp.1) j (by simp [hj, hkeys j hj])
    unfold gameParam
    rw [hi]
    simp [hparam i hiD, keysDealerState]
  · obtain ⟨i, hi, hiD⟩ := find?_honest
      (fun i => decide (i ∉ D.1 ∧ ((Held.public ⟨keys, kept⟩).publicParam i).isSome = true))
      (fun i hp => by simp only [decide_eq_true_eq] at hp; exact hp.1) j
      (by simp [hj, hkeys j hj, Held.public])
    unfold heldParam
    rw [hi]
    simp [Held.public, hparam i hiD, keysDealerState]

/-- With no difference at the honest operators, the keys `ThresholdLeanXmss.Mpc.hiddenKeys` of
the keys of the seed generation meet `DealerKeys` with the dealer of the seeds of the
emulation and of the pair keys `pairs` at the honest pairs. -/
theorem dealerKeys_dealt {keys : C.Party → Option (Tsig.Keys C)}
    (differ : seedsDiffer D keys = false) (shaped : KeysShaped D keys)
    (present : ∀ i, i ∉ D.1 → (keys i).isSome) (fresh : C.Term → Seed) (pairs : C.Pair → Seed)
    (top : GenTree) :
    DealerKeys D (fun i => (keys i).map (ThresholdLeanXmss.Mpc.hiddenKeys D fresh pairs i))
      (keysDealerState D (gameParam D keys)
        (fun T => if KnownTo D.1 T then gameSeeds D keys T else fresh T)
        (fun p => if Hidden D (.pair p) then pairs p else gamePairs D keys p) top) top := by
  refine dealerKeys_of_keysOn (fun i hi => ?_) top
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (present i hi)
  rw [hk, keysOn_game D keys differ shaped hi hk, Option.map_some,
    hiddenKeys_keysOn D fresh pairs _ _ _ hi]

section Shaped

variable {ι : Type} {hs : OracleSpec ι} {E : Type}

/-- Each computation reaches each result with no condition on its queries. -/
private theorem reach_true {κ : Type} {spec : OracleSpec κ} {α : Type} :
    ∀ oa : OracleComp spec α, Reach (fun _ => True) (fun _ => True) oa
  | .pure _ => trivial
  | .liftBind _ k => ⟨trivial, fun u => reach_true (k u)⟩

variable (real : Hash C (OracleComp (unifSpec + hs))) (D)

/-- The keys of `deriveKeysIdeal` have the shape of `deriveKeys`. -/
private theorem reach_deriveKeysIdeal (priv : SeedPriv C) (i : C.Party) (view : C.Party → Parts C) :
    Reach (fun _ => True) (DerivedShaped i) (deriveKeysIdeal (hiddenHash real D) D priv i view) := by
  unfold deriveKeysIdeal
  refine reach_bind (Q := fun _ => True) _ _ (reach_true _) fun parameter _ => ?_
  refine reach_bind _ _ (reach_mapM_forall₂ (R := fun T s => i ∉ C.holders T → s = zeroSeed) _
    (fun T => ?_) C.terms) fun term hterm => ?_
  · split_ifs with h h'
    · exact reach_mono (fun _ h => h) (fun _ _ h' => absurd h h') _ (reach_true _)
    · exact reach_pure fun h' => absurd h h'
    · exact reach_pure fun _ => rfl
  refine reach_bind _ _ (reach_mapM_forall₂ (R := fun j s => j = i → s = zeroSeed) _
    (fun j => ?_) C.parties) fun pair hpair => ?_
  · split_ifs with h h'
    · exact reach_pure fun _ => rfl
    · exact reach_mono (fun _ h => h) (fun _ _ e => absurd e h) _ (reach_true _)
    · exact reach_pure fun e => absurd e h
  refine reach_pure ⟨fun T hT => ?_, ?_⟩
  · have mem : T ∈ C.terms := by simp [Committee.terms]
    have hk := forall₂_getD (d := zeroSeed) hterm (C.terms.idxOf T) (List.idxOf_lt_length_of_mem mem)
    rw [List.getElem_idxOf] at hk
    exact hk hT
  · have hk := forall₂_getD (d := zeroSeed) hpair i.val (by simp [Committee.parties])
    exact hk (by simp [Committee.parties])

/-- The keys of the ideal seed generation of operator `i` have the shape of `deriveKeys`. -/
private theorem reach_seedGenIdeal (priv : SeedPriv C) (i : C.Party) (own : Parts C) :
    Reach (PartyQuery (hs := StreamWorld hs C) C E fun _ => True)
      (fun o => ∀ k, o = some k → KeyShaped i k.1)
      (seedGenIdeal (E := E) (G := RealSpec) (hiddenHash real D) D priv i own).run := by
  unfold seedGenIdeal idealCommit idealReveal idealEcho
  refine reach_localStep_bind _ _ (reach_true _) fun commitments _ => ?_
  refine reach_exchange_bind _ _ (fun _ h => by cases h) fun committed => ?_
  refine reach_exchange_bind _ _ (fun _ h => by cases h) fun revealed => ?_
  refine reach_localStep_bind _ _ (reach_true _) fun opens _ => ?_
  refine reach_require_bind _ _ (fun _ h => by cases h) ?_
  refine reach_localStep_bind _ _ (reach_deriveKeysIdeal D real priv i _) fun keys hkeys => ?_
  refine reach_localStep_bind _ _ (reach_true _) fun shared _ => ?_
  refine reach_exchange_bind _ _ (fun _ h => by cases h) fun received => ?_
  refine reach_require_bind _ _ (fun _ h => by cases h) ?_
  exact reach_pure fun k e => by cases e; exact hkeys

variable (aes : Aes)

/-- **The keys of the ideal seed phase have the shape of `deriveKeys`**, and so have its kept
keys. -/
theorem seedPhaseIdeal_shaped (net : NetAdversary HashSpec C E)
    (z : net.State × (C.Party → Option (Tsig.Keys C)) × Bool)
    (hz : z ∈ support (seedPhaseIdeal aes D net)) :
    KeysShaped D (committed z.2.2 z.2.1) := by
  unfold seedPhaseIdeal at hz
  obtain ⟨own, _, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
  obtain ⟨priv, _, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
  erw [support_map] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  unfold seedPhaseIdealWith at hy
  obtain ⟨state, _, hy⟩ := (mem_support_bind_iff _ _ _).1 hy
  obtain ⟨⟨state', out⟩, hout, hy⟩ := (mem_support_bind_iff _ _ _).1 hy
  obtain ⟨⟨state'', ok⟩, _, hy⟩ := (mem_support_bind_iff _ _ _).1 hy
  simp at hy
  subst hy
  intro i k hi hk
  have hk' : (out i).map Prod.fst = some k := by
    unfold committed at hk
    split_ifs at hk
    exact hk
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hk'
  exact executePhase_out D (liftNet net) setupRounds state _ (fun i a => KeyShaped i a.1)
    (fun j _ st hst => advance_stepOut _ _ (reach_support _ (reach_seedGenIdeal
      D (romHash C aes) priv j (own j))) st hst) _ hout i a ha

end Shaped

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing
