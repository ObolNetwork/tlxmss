module

public import ThresholdLeanXmssDkg.Proofs.Mpc.HiddenKeys.SeedHideLogged
public import ThresholdLeanXmssDkg.Proofs.Mpc.ByteOracle.HopHonest

/-!
# Seed hiding in the real game

The fresh-table hit probability bounds the real guess probability up to the resampling error and
the chance of a table collision.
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

section Count

variable (aes : Aes)

/-- No stream cell is a cell of the seed generation. -/
private theorem not_seedGenCell_streamCell (k : Seed) : ¬ SeedGenCell C (streamCell (C := C) k) :=
  not_seedGenCell_setupBytes (q := .streamKey k) fun h => h

/-- The byte world as calls keeps each bound on the calls at the cells of the seed generation. -/
private theorem isQueryBoundP_run_byteFlagImpl (Hid : KeyName C → Prop) (val : KeyName C → Seed) {α : Type}
    (oa : OracleComp (unifSpec + StreamWorld HashSpec C) α) (n : ℕ)
    (h : IsQueryBoundP oa (WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C)) n) (b : Bool) :
    IsQueryBoundP ((simulateQ (byteFlagImpl aes Hid val) oa).run b)
      (WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C)) n := by
  induction oa using OracleComp.inductionOn generalizing n b with
  | pure a => exact isQueryBoundP_pure _ _ _
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map, StateT.run_bind]
    rcases t with m | x | x
    · simp only [byteFlagImpl, StateT.run_lift, bind_assoc, pure_bind]
      exact (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨h.1, fun u => ih u _ (h.2 u) b⟩
    · simp only [byteFlagImpl, StateT.run_mk, bind_map_left]
      exact (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨h.1, fun u => ih u _ (h.2 u) _⟩
    · simp only [byteFlagImpl, StateT.run_lift, bind_assoc, pure_bind, bind_map_left]
      have hn : ¬ WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C) (.inr (.inr x)) := id
      have hs : ¬ WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C)
          (.inr (.inl (streamCell (C := C) x.1.2))) := not_seedGenCell_streamCell _
      refine (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨Or.inl hs, fun u => ?_⟩
      have h2 := ih _ _ (h.2 (aes.eval (aesKeyOf u) x.2)) b
      simp only [hn, ite_false] at h2
      simp only [hs, ite_false]
      exact h2

/-- `logRest` keeps each bound of `f` on the calls at the cells of the seed generation. -/
theorem isQueryBoundP_logRest {S β : Type}
    (f : S × (C.Party → Option (Tsig.Keys C)) × Bool → OracleComp (unifSpec + StreamWorld HashSpec C) β)
    (Hid : S × (C.Party → Option (Tsig.Keys C)) × Bool → KeyName C → Prop)
    (valOf : S × (C.Party → Option (Tsig.Keys C)) × Bool → KeyName C → Seed)
    (G : S × (C.Party → Option (Tsig.Keys C)) × Bool → Prop) (n : ℕ)
    (hf : ∀ x, IsQueryBoundP (f x) (WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C)) n)
    (z : (S × List HashInput) × (C.Party → Option (Tsig.Keys C)) × Bool) :
    IsQueryBoundP (logRest aes f Hid valOf G z)
      (WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C)) n := by
  unfold logRest
  split
  · rw [isQueryBoundP_map_iff]
    exact isQueryBoundP_run_byteFlagImpl aes _ _ _ n (hf _) false
  · exact isQueryBoundP_pure _ _ _

variable [Field E] [Algebra Bit E] (K : Constants C E) (F : MpcFamily C) (sep : F.Separated) (mode : ReshareMode)
  (sessions : ℕ)

include sep in
/-- If the monitor avoids seed-generation cells, the real phase bounds calls to those cells by
the ceremony rounds, the adversary's own queries and auxiliary answers. -/
private theorem sessionMainPhase_seedGenCount (D : Coalition C)
    (monitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
      OracleComp (unifSpec + StreamWorld HashSpec C) Bool)
    (hmonitor : ∀ keys tree outputs, IsQueryBoundP (monitor keys tree outputs)
      (WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C)) 0)
    {X : MpcAux HashSpec F} (A : MpcAdversary HashSpec F E X) (step main asked answer : ℕ)
    (hround : ∀ state sent, IsQueryBoundP (A.net.round state sent) (IsNetHash HashSpec) step)
    (hmain : IsQueryBoundP A.main (IsMpcMainHash HashSpec F X A.net.State) main)
    (hasked : IsQueryBoundP A.main (IsMpcAuxQuery HashSpec F X A.net.State) asked)
    (hanswer : ∀ held state x, IsQueryBoundP (X.answer held state x) (IsNetHash HashSpec) answer)
    (x : A.liftStreams.net.State × (C.Party → Option (Tsig.Keys C)) × Bool) :
    IsQueryBoundP (sessionMainPhase aes K F mode sessions D monitor A x)
      (WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C))
      (sessions * (F.fuel mode + 1) * step + main + asked * answer) := by
  unfold sessionMainPhase
  refine AnySpec.sessionMain_count (WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C))
    (hiddenHash (romHash C aes) D) F mode D sessions _ monitor A.liftStreams
    (fun _ h => h) (fun _ _ => isQueryBoundP_pure _ _ _) (fun session tree parties hp j hj => ?_)
    (sep.vote_seedGenFree aes D) step main asked answer
    (fun state sent => liftStreams_netHash_bound (hround state sent))
    (liftStreams_mainHash_bound A hmain) (liftStreams_auxQuery_bound A hasked) _
    (fun held state x _ => liftStreams_netHash_bound (hanswer held state x))
    (fun tree outputs => hmonitor _ tree outputs)
  rw [mem_support_pure_iff] at hp
  subst hp
  show IsQueryBoundP (sessionParty F (hiddenHash (romHash C aes) D) K mode session j
    (committed x.2.2 x.2.1 j) tree).run _ 0
  unfold sessionParty
  split
  · exact isQueryBoundP_pure _ _ _
  · have e : AnySpec.PartyCounted (C := C) (E := E)
        (WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C)) =
        PartyCounted (hs := HashSpec) (C := C) (E := E) (SeedGenCell C) :=
      funext fun t => by rcases t with (t | t) | t <;> rfl
    rw [e]
    exact party_seedGenFree K mode aes D (seedGenFreeSteps K mode aes) none _ _ _ _ _

end Count

section Fresh

/-- For keys from an injective table, the agreed values recover the table at every live hidden
name. -/
theorem honestAgree_tableKeys (D : Coalition C) {S : Type}
    (x : S × (C.Party → Option (Tsig.Keys C)) × Bool) (v : KeyName C → Seed)
    (hv : ∀ m ∈ (Finset.univ : Finset (KeyName C)), ∀ m' ∈ (Finset.univ : Finset (KeyName C)),
      v m = v m' → m = m') :
    HonestAgree D (committed (tableKeys D v x).2.2 (tableKeys D v x).2.1) ∧
      ∀ n, Hidden D n → LiveName D (committed (tableKeys D v x).2.2 (tableKeys D v x).2.1) n →
        agreeVal D (committed (tableKeys D v x).2.2 (tableKeys D v x).2.1) n = v n := by
  let y := (x, (fun T => v (.term T)), (fun q => v (.pair q)))
  have hpriv : ∀ n, Hidden D n → privVal ⟨fun _ _ => zeroSeed, y.2.1, y.2.2⟩ n = v n := by
    rintro (_ | T | q) hn
    · exact (hn : False).elim
    · rfl
    · rfl
  have hagree : HonestAgree D (committed y.1.2.2 (dealtOf D y)) :=
    honestAgree_dealt D y (fun _ _ => zeroSeed) fun n n' hn hn' e =>
      hv n (Finset.mem_univ _) n' (Finset.mem_univ _) (by rw [← hpriv n hn, ← hpriv n' hn', e])
  refine ⟨hagree, fun n hn hl => ?_⟩
  rw [← hpriv n hn]
  exact keysAgree_live_eq (agreeVal_spec hagree).2 (keysAgree_dealt D y _) hn hl

end Fresh

section Real

variable (aes : Aes) (Th : HashInput → HashOutput)

attribute [local irreducible] sampleSeeds samplePairKeys in
/-- The resampling keeps a phase with no stream call. -/
private theorem reach_resampledPhase {σ : Type} (D : Coalition C)
    (phase : OracleComp (unifSpec + StreamWorld HashSpec C) (σ × (C.Party → Option (Tsig.Keys C)) × Bool))
    (h : Reach NoStreamQuery (fun _ => True) phase) :
    Reach NoStreamQuery (fun _ => True) (resampledPhase D phase) := by
  unfold resampledPhase
  exact reach_bind _ _ h fun _ _ => reach_bind _ _ (reach_liftComp_noStream (sampleSeeds (C := C)))
    fun _ _ => reach_bind _ _ (reach_liftComp_noStream (samplePairKeys (C := C))) fun _ _ =>
      reach_pure trivial

/-- After seed resampling, the fresh-table hit probability plus the table collision term bounds
acceptance of the logged continuation. -/
theorem streamAccepts_resampled_le_freshHitRun (D : Coalition C) (net : NetAdversary HashSpec C E)
    (hlog : SeedPhaseLogged aes Th D net) {β γ : Type}
    (f : net.State × (C.Party → Option (Tsig.Keys C)) × Bool →
      OracleComp (unifSpec + StreamWorld HashSpec C) β)
    (Hid : net.State × (C.Party → Option (Tsig.Keys C)) × Bool → KeyName C → Prop)
    (valOf : net.State × (C.Party → Option (Tsig.Keys C)) × Bool → KeyName C → Seed)
    (G : net.State × (C.Party → Option (Tsig.Keys C)) × Bool → Prop)
    (g : net.State × (C.Party → Option (Tsig.Keys C)) × Bool → OracleComp (NamedWorld C (KeyCell C)) γ)
    (hG : ∀ x (v : KeyName C → Seed), (∀ m ∈ (Finset.univ : Finset (KeyName C)),
      ∀ m' ∈ (Finset.univ : Finset (KeyName C)), v m = v m' → m = m') →
      G (tableKeys D v x) ∧ ∀ n, Hid (tableKeys D v x) n → valOf (tableKeys D v x) n = v n)
    (hfg : ∀ x (v : KeyName C → Seed), (∀ m ∈ (Finset.univ : Finset (KeyName C)),
      ∀ m' ∈ (Finset.univ : Finset (KeyName C)), v m = v m' → m = m') → ∀ s : KeyState C,
      Pr{let w ← (simulateQ (hitImpl aes (Hid (tableKeys D v x)) (valOf (tableKeys D v x)))
          (f (tableKeys D v x))).run (s, false)}[w.2.2 = true] ≤
        Pr{let w ← (simulateQ (hitImpl aes (· ∈ (Finset.univ : Finset (KeyName C))) v)
          (simulateQ (namedImpl keyCell v) (g x))).run (s, false)}[w.2.2 = true]) :
    streamAccepts (baseCache Th) (resampledPhase D (seedPhase (hiddenHash (romHash C aes) D) D
        (liftNet (logNet net))) >>= logRest aes f Hid valOf G) ≤
      (Pr{let b ← (freshHitRun aes (seedPhase (hiddenHash (romHash C aes) D) D (liftNet net)) g
        (KeyState.init (baseCache Th)))}[b = true]).toReal + keyTableTerm C := by
  have hr : Reach NoStreamQuery (fun _ => True) (resampledPhase D (seedPhase (hiddenHash (romHash C aes) D) D
      (liftNet (logNet net))) >>= logRest aes f Hid valOf G) :=
    reach_bind _ _ (reach_resampledPhase D _ (seedPhase_noStream aes D _
      (reach_liftStreams_of (fun _ => trivial) (fun _ => trivial) _)
      fun _ _ => reach_liftStreams_of (fun _ => trivial) (fun _ => trivial) _))
      fun z _ => reach_logRest aes f Hid valOf G z
  rw [streamAccepts_eq_byte aes _ _ hr, ← seedPhase_logNet (hiddenHash (romHash C aes) D) D net]
  have h := resampled_le_freshHitRun_of aes D
    (seedPhase (hiddenHash (romHash C aes) D) D (liftNet (logNet net)))
    (KeyState.init (baseCache Th)) (fun z hz k h => (hlog z hz k).2 h) f Hid valOf G g hG hfg
  have hne : ((hitNames C).choose 2 : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.inv_ne_top.2 (pow_ne_zero _ two_ne_zero))
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨prEvent_ne_top _, hne⟩) h).trans (le_of_eq ?_)
  rw [ENNReal.toReal_add (prEvent_ne_top _) hne]
  refine congrArg (_ + ·) ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast,
    ENNReal.toReal_ofNat, ← div_eq_mul_inv]
  rfl

end Real

section Resamples

variable (aes : Aes) (Th : HashInput → HashOutput)

variable (C E) in
/-- **Seed resampling with error**. Under the committee and query bounds, replacing hidden keys
by fresh values decreases acceptance by at most the specified error. -/
def SeedPhaseResamplesWith (err : ℕ → ℝ) : Prop :=
  C.n ≤ 32 → ∀ (D : Coalition C) (net : NetAdversary HashSpec C E) (start step tail q : ℕ),
    start + (setupRounds + 1) * step + tail ≤ q →
    IsQueryBoundP net.start (IsNetHash HashSpec) start →
    (∀ state sent, IsQueryBoundP (net.round state sent) (IsNetHash HashSpec) step) →
    ∀ rest : net.State × (C.Party → Option (Tsig.Keys C)) × Bool →
      OracleComp (unifSpec + StreamWorld HashSpec C) Bool,
    (∀ z, IsQueryBoundP (rest z) (WorldCounted (hs := HashSpec) (SeedGenCell C)) tail) →
    streamAccepts (baseCache Th) (seedPhase (hiddenHash (romHash C aes) D) D (liftNet net) >>= rest) ≤
      streamAccepts (baseCache Th)
        (resampledPhase D (seedPhase (hiddenHash (romHash C aes) D) D (liftNet net)) >>= rest) +
        err q

end Resamples

section Claim

variable [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] (aes : Aes)
  (Th : HashInput → HashOutput) (K : Constants C E) (F : MpcFamily C) (sep : F.Separated) (mode : ReshareMode)
  (sessions : ℕ)

include sep in
omit [Fintype E] [DecidableEq E] in
/-- For a compatible monitor that avoids seed-generation cells, the fresh-table hit probability
plus the table and resampling errors bounds the real guess probability. -/
theorem mpcGuess_le_of_resamples (err : ℕ → ℝ) (hres : SeedPhaseResamplesWith C E aes Th err)
    (monitor : Coalition C → (C.Party → Option (Tsig.Keys C)) → F.Request →
      (C.Party → Option F.Out) → OracleComp (unifSpec + StreamWorld HashSpec C) Bool)
    (namedMonitor : Coalition C → (KeyName C → Seed) → (C.Party → Option (Tsig.Keys C)) → F.Request →
      (C.Party → Option F.Out) → OracleComp (NamedWorld C (KeyCell C)) Bool)
    (hmonitor : ∀ D (p v : KeyName C → Seed), (∀ n, p n ≠ zeroSeed) → ∀ keys tree outputs,
      simulateQ (namedImpl keyCell v) (namedMonitor D p keys tree outputs) =
        monitor D (fun i => (keys i).map (relabelKeys (placeMap p v Finset.univ))) tree outputs)
    (hcount : ∀ D keys tree outputs, IsQueryBoundP (monitor D keys tree outputs)
      (WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C)) 0) :
    C.n ≤ 32 → ∀ (D : Coalition C) (X : KeyedAux HashSpec F)
      (A : MpcAdversary HashSpec F E (X.toAux (romHash C aes).toHash)) (q : ℕ),
      MpcHashBounded mode sessions A q →
      ∀ pl : A.liftStreams.net.State × (C.Party → Option (Tsig.Keys C)) × Bool → KeyName C → Seed,
        (∀ x, Placeholders x.2.1 (pl x)) →
        (Pr{let b ← guessRun aes (seedPhase (hiddenHash (romHash C aes) D) D A.liftStreams.net)
              (sessionMainPhase aes K F mode sessions D (monitor D) A)
              (fun x n => Hidden D n ∧ LiveName D (committed x.2.2 x.2.1) n)
              (fun x => agreeVal D (committed x.2.2 x.2.1))
              (fun x => HonestAgree D (committed x.2.2 x.2.1))
              (KeyState.init (baseCache Th))}[b = true]).toReal ≤
          (Pr{let b ← mpcFreshRun aes Th K F mode sessions namedMonitor
                D A pl}[b = true]).toReal + (keyTableTerm C + err q) := by
  intro hn D X A q budget pl hpl
  obtain ⟨start, step, main, asked, answer, hsum, hstart, hstep, hmain, hasked, hanswer⟩ := budget
  have hq : start + (setupRounds + 1) * step +
      (sessions * (F.fuel mode + 1) * step + main + asked * answer) ≤ q := by
    have e : mpcRounds F mode sessions * step =
        (setupRounds + 1) * step + sessions * (F.fuel mode + 1) * step := by
      unfold mpcRounds
      ring
    omega
  have hT1 := guessRun_le_logRest aes Th D A.net (seedPhaseLogged aes Th D A.net)
    (sessionMainPhase aes K F mode sessions D (monitor D) A)
    (fun x n => Hidden D n ∧ LiveName D (committed x.2.2 x.2.1) n)
    (fun x => agreeVal D (committed x.2.2 x.2.1)) (fun x => HonestAgree D (committed x.2.2 x.2.1))
  have hR := hres hn D (logNet A.net) start step _ q hq
    (logNet_start_bound A.net start hstart) (logNet_round_bound A.net step hstep)
    (logRest aes (sessionMainPhase aes K F mode sessions D (monitor D) A)
      (fun x n => Hidden D n ∧ LiveName D (committed x.2.2 x.2.1) n)
      (fun x => agreeVal D (committed x.2.2 x.2.1)) (fun x => HonestAgree D (committed x.2.2 x.2.1)))
    (isQueryBoundP_logRest aes _ _ _ _ _ fun x => sessionMainPhase_seedGenCount aes K F sep
      mode sessions D (monitor D) (hcount D) A step main asked answer hstep hmain hasked
      hanswer x)
  have hT2 := streamAccepts_resampled_le_freshHitRun aes Th D A.net (seedPhaseLogged aes Th D A.net)
    (sessionMainPhase aes K F mode sessions D (monitor D) A)
    (fun x n => Hidden D n ∧ LiveName D (committed x.2.2 x.2.1) n)
    (fun x => agreeVal D (committed x.2.2 x.2.1)) (fun x => HonestAgree D (committed x.2.2 x.2.1))
    (fun x => sessionNamedPhase aes D Finset.univ (pl x) K F mode
      sessions (namedMonitor D (pl x)) A x.1
      (dealtOf D (x, fun T => pl x (.term T), fun q => pl x (.pair q))) x.2.2)
    (fun x v hv => ⟨(honestAgree_tableKeys D x v hv).1,
      fun n hn => (honestAgree_tableKeys D x v hv).2 n hn.1 hn.2⟩)
    (fun x v hv s => prEvent_mpcHit_le_named aes D Finset.univ (pl x) K F mode
      sessions (monitor D) (namedMonitor D (pl x)) A v (hmonitor D (pl x) v (hpl x).2.1)
      (tableKeys D v x) (dealtOf D (x, fun T => pl x (.term T), fun q => pl x (.pair q)))
      (dealtOf_placeMap D Finset.univ (pl x) v x (fun n _ n' _ e => (hpl x).1 e)
        (fun _ => Finset.mem_univ _) (fun _ => Finset.mem_univ _)
        fun i k hk n _ => (hpl x).2.2 i k hk n)
      (fun n _ => Finset.mem_univ n) (fun n hn hl => ((honestAgree_tableKeys D x v hv).2 n hn hl).symm)
      s false)
  have h12 := hT1.trans hR
  have h3 := add_le_add_left hT2 (err q)
  have h123 := h12.trans h3
  have h4 : (Pr{let b ← (freshHitRun aes (seedPhase (hiddenHash (romHash C aes) D) D (liftNet A.net))
      (fun x => sessionNamedPhase aes D Finset.univ (pl x) K F mode
        sessions (namedMonitor D (pl x)) A x.1
        (dealtOf D (x, fun T => pl x (.term T), fun q => pl x (.pair q))) x.2.2)
      (KeyState.init (baseCache Th)))}[b = true]).toReal + keyTableTerm C + err q ≤
      (Pr{let b ← (mpcFreshRun aes Th K F mode sessions namedMonitor
        D A pl)}[b = true]).toReal + (keyTableTerm C + err q) := by
    have e : mpcFreshRun aes Th K F mode sessions namedMonitor D A pl =
        freshHitRun aes (seedPhase (hiddenHash (romHash C aes) D) D (liftNet A.net))
          (fun x => sessionNamedPhase aes D Finset.univ (pl x) K F mode
            sessions (namedMonitor D (pl x)) A x.1
            (dealtOf D (x, fun T => pl x (.term T), fun q => pl x (.pair q))) x.2.2)
          (KeyState.init (baseCache Th)) := rfl
    rw [e]
    linarith
  exact h123.trans h4

end Claim

end ThresholdLeanXmss.Mpc
