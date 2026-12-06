module

public import ThresholdLeanXmssDkg.Proofs.Mpc.ByteOracle.HopSeed

/-!
# The hit bound of the ideal game from the hiding of the seed phase

`IdealSeedHides` states that after the seed generation and the draw of the dealt keys the values of
the names of the real keys can be drawn again, for the ideal phase by name on placeholder keys.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {C : Committee} {E : Type}

/-- Under the committee size bound, placeholders can avoid both sets of keys. -/
theorem exists_placeholders_two_keys (hn : C.n ≤ 32) (keys keys' : C.Party → Option (Tsig.Keys C)) :
    ∃ p, Placeholders keys p ∧ Placeholders keys' p := by
  have hT : Fintype.card C.Term ≤ 2 ^ 32 :=
    card_term_le_pow.trans (Nat.pow_le_pow_right (by norm_num) hn)
  have hroom : (heldKeySet keys ∪ heldKeySet keys').card + Fintype.card (KeyName C) ≤ 2 ^ 256 := by
    have h0 := Finset.card_union_le (heldKeySet keys) (heldKeySet keys')
    have h1 := card_heldKeySet_le keys
    have h1' := card_heldKeySet_le keys'
    have h2 := card_keyName_le (C := C)
    have h3 : C.n * (Fintype.card C.Term + C.n) ≤ 32 * (2 ^ 32 + 32) :=
      Nat.mul_le_mul hn (Nat.add_le_add hT hn)
    have h4 : C.n * C.n ≤ 32 * 32 := Nat.mul_le_mul hn hn
    omega
  obtain ⟨p, hinj, hR⟩ := exists_injective_avoid _ hroom
  have hA : ∀ n s, s ∈ heldKeySet keys → p n ≠ s := fun n s hs h =>
    hR n (Finset.mem_union_left _ (h ▸ hs))
  have hB : ∀ n s, s ∈ heldKeySet keys' → p n ≠ s := fun n s hs h =>
    hR n (Finset.mem_union_right _ (h ▸ hs))
  exact ⟨p, ⟨hinj, fun n => hA n _ (Finset.mem_insert_self _ _), fun i k hk n =>
      ⟨fun T => hA n _ ((mem_heldKeySet hk).1 T), fun j => hA n _ ((mem_heldKeySet hk).2 j)⟩⟩,
    ⟨hinj, fun n => hB n _ (Finset.mem_insert_self _ _), fun i k hk n =>
      ⟨fun T => hB n _ ((mem_heldKeySet hk).1 T), fun j => hB n _ ((mem_heldKeySet hk).2 j)⟩⟩⟩

/-- Sampling the dealt keys preserves the byte world reached by seed generation. -/
private theorem mem_support_dealtSeedPhase (aes : Aes) (D : Coalition C)
    (net : NetAdversary (StreamWorld HashSpec C) C E) (s : KeyState C)
    (z : ((net.State × (C.Party → Option (Tsig.Keys C)) × Bool) × (C.Term → Seed) ×
      (C.Pair → Seed)) × KeyState C)
    (hz : z ∈ support ((simulateQ (byteKeyImpl aes) (dealtSeedPhase aes D net)).run s)) :
    ∃ z1 ∈ support ((simulateQ (byteKeyImpl aes)
      (seedPhase (hiddenHash (romHash C aes) D) D net)).run s), z.2 = z1.2 := by
  unfold dealtSeedPhase at hz
  generalize (sampleSeeds (C := C)) = μ1 at hz
  generalize (samplePairKeys (C := C)) = μ2 at hz
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_byteKeyImpl_liftComp, bind_map_left,
    simulateQ_pure, StateT.run_pure, support_bind, Set.mem_iUnion, support_pure,
    Set.mem_singleton_iff] at hz
  obtain ⟨z1, hz1, t, -, w, -, rfl⟩ := hz
  exact ⟨z1, hz1, rfl⟩

variable [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
variable (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E) (F : MpcFamily C)
  (mode : ReshareMode) (sessions : ℕ)

/-- The hit run over a fresh table of the ideal game by name on the placeholder keys `pl y`. The
dealt keys and the seeds of the dealer stay the values of `y`. -/
def idealFreshRun (D : Coalition C) {X : KeyedAux HashSpec F}
    (A : MpcAdversary HashSpec F E (X.toAux (romHash C aes).toHash))
    (pl : (A.liftStreams.net.State × (C.Party → Option (Tsig.Keys C)) × Bool) × (C.Term → Seed) ×
      (C.Pair → Seed) → KeyName C → Seed) :
    ProbComp Bool :=
  freshHitRun aes (dealtSeedPhase aes D A.liftStreams.net)
    (fun y => idealKeysNamedPhase aes D Finset.univ (pl y) K F mode
      sessions A y.1.1 (gameSeeds D (committed y.1.2.2 (dealtOf D y)))
      (gameSeeds D (committed y.1.2.2 (dealtOf D (y.1, fun T => pl y (.term T),
        fun q => pl y (.pair q)))))
      (dealtOf D (y.1, fun T => pl y (.term T), fun q => pl y (.pair q))) (dealtOf D y) y.1.2.2)
    (KeyState.init (baseCache Th))

/-- **Ideal seed hiding**. Under the committee bound, the fresh-table hit probability plus
`seedHideError C q` bounds the ideal guess probability for placeholders that avoid real and
dealt keys. -/
def IdealSeedHides : Prop :=
  C.n ≤ 32 → ∀ (D : Coalition C) (X : KeyedAux HashSpec F)
      (A : MpcAdversary HashSpec F E (X.toAux (romHash C aes).toHash)) (q : ℕ),
      MpcHashBounded mode sessions A q →
      ∀ pl : (A.liftStreams.net.State × (C.Party → Option (Tsig.Keys C)) × Bool) ×
          (C.Term → Seed) × (C.Pair → Seed) → KeyName C → Seed,
        (∀ y, Placeholders y.1.2.1 (pl y) ∧ Placeholders (dealtOf D y) (pl y)) →
        (Pr{let b ← guessRun aes (dealtSeedPhase aes D A.liftStreams.net)
              (idealMainPhase aes K F mode sessions D A)
              (fun y n => Hidden D n ∧ LiveName D (committed y.1.2.2 y.1.2.1) n)
              (fun y => agreeVal D (committed y.1.2.2 y.1.2.1))
              (fun y => HonestAgree D (committed y.1.2.2 y.1.2.1))
              (KeyState.init (baseCache Th))}[b = true]).toReal ≤
          (Pr{let b ← idealFreshRun aes Th K F mode sessions D A pl}[b = true]).toReal +
            seedHideError C q

variable {F} in
private theorem idealKeyHitError_eq (q : ℕ) :
    idealKeyHitError C q =
      keyGuessTerm C q + keyKnownTerm C + dealerKeyTerm C + seedHideError C q := by
  unfold idealKeyHitError
  rw [keyHitError_eq]
  ring

omit [Fintype E] [DecidableEq E] in
/-- Seed hiding, the restriction to calls by name and the byte query budget outside held and
dealer keys imply the ideal hit bound. -/
theorem idealHitBounded_of_seedHides
    (seed : IdealSeedHides aes Th K F mode sessions)
    (hreach : C.n ≤ 32 → ∀ (D : Coalition C) (X : KeyedAux HashSpec F)
      (A : MpcAdversary HashSpec F E (X.toAux (romHash C aes).toHash))
      (y : (A.liftStreams.net.State × (C.Party → Option (Tsig.Keys C)) × Bool) × (C.Term → Seed) ×
        (C.Pair → Seed)) (p : KeyName C → Seed),
      Placeholders y.1.2.1 p → Placeholders (dealtOf D y) p →
      Reach (NamedIn Finset.univ) (fun _ => True)
        (idealKeysNamedPhase aes D Finset.univ p K F mode sessions
          A y.1.1 (gameSeeds D (committed y.1.2.2 (dealtOf D y)))
          (gameSeeds D (committed y.1.2.2 (dealtOf D (y.1, fun T => p (.term T),
            fun q => p (.pair q)))))
          (dealtOf D (y.1, fun T => p (.term T), fun q => p (.pair q))) (dealtOf D y) y.1.2.2))
    (hcount : ∀ (D : Coalition C) (X : KeyedAux HashSpec F)
      (A : MpcAdversary HashSpec F E (X.toAux (romHash C aes).toHash)) (step main asked answer : ℕ),
      (∀ state sent, IsQueryBoundP (A.net.round state sent) (IsNetHash HashSpec) step) →
      IsQueryBoundP A.main (IsMpcMainHash HashSpec F (X.toAux (romHash C aes).toHash) A.net.State)
        main →
      IsQueryBoundP A.main (IsMpcAuxQuery HashSpec F (X.toAux (romHash C aes).toHash) A.net.State)
        asked →
      (∀ held state x, IsQueryBoundP ((X.toAux (romHash C aes).toHash).answer held state x)
        (IsNetHash HashSpec) answer) →
      ∀ (y : (A.liftStreams.net.State × (C.Party → Option (Tsig.Keys C)) × Bool) ×
          (C.Term → Seed) × (C.Pair → Seed)) (p : KeyName C → Seed),
        Placeholders y.1.2.1 p → Placeholders (dealtOf D y) p →
        ∃ Fs : Finset Seed, Fs.card ≤ heldKeyCount C + prssKeyCount C ∧
          IsQueryBoundP (idealKeysNamedPhase aes D Finset.univ p K F
            mode sessions A y.1.1 (gameSeeds D (committed y.1.2.2 (dealtOf D y)))
            (gameSeeds D (committed y.1.2.2 (dealtOf D (y.1, fun T => p (.term T),
              fun q => p (.pair q)))))
            (dealtOf D (y.1, fun T => p (.term T), fun q => p (.pair q))) (dealtOf D y) y.1.2.2)
            (KeyedByte (C := C) (keyCell (C := C)) Fs)
            (sessions * (F.fuel mode + 1) * step + main + asked * answer)) :
    IdealHitBounded aes Th K F mode sessions := by
  intro hn D X A q budget
  obtain ⟨pl, hpl⟩ : ∃ pl : (A.liftStreams.net.State × (C.Party → Option (Tsig.Keys C)) × Bool) ×
      (C.Term → Seed) × (C.Pair → Seed) → KeyName C → Seed,
      ∀ y, Placeholders y.1.2.1 (pl y) ∧ Placeholders (dealtOf D y) (pl y) :=
    ⟨fun y => Classical.choose (exists_placeholders_two_keys hn y.1.2.1 (dealtOf D y)),
      fun y => Classical.choose_spec (exists_placeholders_two_keys hn y.1.2.1 (dealtOf D y))⟩
  refine (seed hn D X A q budget pl hpl).trans ?_
  obtain ⟨start, step, main, asked, answer, hsum, hstart, hstep, hmain, hasked, hanswer⟩ := budget
  rw [idealKeyHitError_eq]
  suffices h : (Pr{let b ← idealFreshRun aes Th K F mode sessions
                    D A pl}[b = true]).toReal ≤
      keyGuessTerm C q + keyKnownTerm C + dealerKeyTerm C by
    linarith
  set n := sessions * (F.fuel mode + 1) * step + main + asked * answer
  have hnat : ∀ S Fs : Finset Seed, S.card ≤ start + (setupRounds + 1) * step →
      Fs.card ≤ heldKeyCount C + prssKeyCount C →
      Fintype.card (KeyName C) * (S.card + Fs.card + n) ≤
        hitNames C * q + hitNames C * heldKeyCount C + hitNames C * prssKeyCount C := by
    intro S Fs hS hF
    have hL : Fintype.card (KeyName C) ≤ hitNames C := card_keyName_le_hitNames
    have hq : S.card + n ≤ q := by
      have e : mpcRounds F mode sessions * step =
          (setupRounds + 1) * step + sessions * (F.fuel mode + 1) * step := by
        unfold mpcRounds
        ring
      omega
    calc Fintype.card (KeyName C) * (S.card + Fs.card + n) ≤
          hitNames C * (q + heldKeyCount C + prssKeyCount C) := Nat.mul_le_mul hL (by omega)
      _ = hitNames C * q + hitNames C * heldKeyCount C + hitNames C * prssKeyCount C := by ring
  have hP : Pr{let b ← idealFreshRun aes Th K F mode sessions D A pl}[b = true] ≤
      ((hitNames C * q + hitNames C * heldKeyCount C + hitNames C * prssKeyCount C : ℕ) :
        ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
    unfold idealFreshRun freshHitRun
    refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun z hz => ?_
    obtain ⟨hu, hb'⟩ := simulateQ_byteKeyImpl_noStream aes _ (dealtSeedPhase_noStream aes D A)
      (KeyState.init (baseCache Th)) (fun _ => rfl) rfl z hz
    obtain ⟨z1, hz1, hzz⟩ := mem_support_dealtSeedPhase aes D _ _ z hz
    obtain ⟨S, hS, hcell⟩ := seedPhase_keyedCellsBound aes hn D A.net start step hstart hstep Th z1
      hz1
    rw [← hzz] at hcell
    obtain ⟨Fs, hF, hcnt⟩ := hcount D X A step main asked answer hstep hmain hasked hanswer z.1
      (pl z.1) (hpl z.1).1 (hpl z.1).2
    have hμ := prEvent_freshNames_mem_le (C := C)
    have hfresh : ∀ v : KeyName C → Seed,
        ¬ (∀ m ∈ Finset.univ, z.2.hash (streamCell (C := C) (v m)) = none) →
          ∃ m ∈ Finset.univ, v m ∈ S :=
      fun v hv => by
        push Not at hv
        obtain ⟨m, hm, h⟩ := hv
        exact ⟨m, hm, hcell (v m) none h⟩
    have hle := prEvent_namedHit_fresh_le aes (cellTags_keyCell hn) (Fintype.card (KeyName C))
      (freshNames (C := C)) hμ _
      (hreach hn D X A z.1 (pl z.1) (hpl z.1).1 (hpl z.1).2) Fs n hcnt z.2 hu hb' S hcell _ hfresh
    refine hle.trans ?_
    gcongr
    exact_mod_cast hnat S Fs hS hF
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (ENNReal.inv_ne_top.2 (pow_ne_zero _ two_ne_zero))) hP).trans (le_of_eq ?_)
  unfold keyGuessTerm keyKnownTerm dealerKeyTerm
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat]
  generalize (2 : ℝ) ^ 256 = d
  push_cast
  ring

end ThresholdLeanXmss.Mpc
