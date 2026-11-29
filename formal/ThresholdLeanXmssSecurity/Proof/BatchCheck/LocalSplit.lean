import ThresholdLeanXmssSecurity.Proof.BatchCheck.Streams
import ThresholdLeanXmssSecurity.Proof.CheckSound
import ThresholdLeanXmssSecurity.Proof.CheckSplit

/-!
# The frame of the stream calls, and the local split of the check

The lift of the covers through a coin and a whole check, and the check of batch `k` from the cache of
a ceremony, come first. The split of the check on the local oracles follows. The known rows of a
check keep the covers, and each stream call of the wrapper of a batch keeps the frame.
-/

section

open OracleComp OracleSpec HashSig LeanXmss ThresholdLeanXmss Finset ENNReal

noncomputable section

namespace ThresholdLeanXmssSecurity

namespace C3

attribute [local instance] Classical.propDecidable

attribute [local irreducible] MonadAttach.support

section Covers

variable {C : Committee} {α : Type}

/-- The four domains of `H` that only a check fills, and a counted call. -/
def CheckDomain : Query C → Prop
  | .coinKey _ _ _ => True
  | .expand _ _ => True
  | .history _ => True
  | .digest _ _ => True
  | _ => False

end Covers

end C3

end ThresholdLeanXmssSecurity

end

end

section

open OracleComp OracleSpec HashSig LeanXmss ThresholdLeanXmss Finset ENNReal

noncomputable section

namespace ThresholdLeanXmssSecurity

namespace S9a

attribute [local instance] Classical.propDecidable

attribute [local irreducible] MonadAttach.support

/-! ## The covers of a cache -/

section Covers

variable {C : Committee} {α : Type}

/-- The four domains of `H` that only a check fills, and a counted call. -/
def CheckDomain : Query C → Prop
  | .coinKey _ _ _ => True
  | .expand _ _ => True
  | .history _ => True
  | .digest _ _ => True
  | _ => False

/-- A call that can fill a cell of the domain `P`. -/
def Fills (P : Query C → Prop) (t : (LocalSpec C).Domain) : Prop :=
  ∃ q, soundQueryProjection t = some q ∧ P q

/-- A local computation with at most `n` calls in the four domains adds at most `n` cells to the
part of `SoundCache` that a call fills. The other calls add nothing. -/
theorem soundCache_local (prims : Primitives) (oa : OracleComp (LocalSpec C) α) :
    ∀ n, IsQueryBoundP oa (Fills CheckDomain) n → ∀ (L : ℕ) (cache : HashCache C) (seen : Finset (Query C))
      (keys : Finset HashOutput), SoundCache L cache seen keys →
    ∀ p ∈ support ((simulateQ (localAnswer prims) oa).run cache),
      ∃ seen' : Finset (Query C), SoundCache L p.2 seen' keys ∧ seen'.card ≤ seen.card + n := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro n _ L cache seen keys hc p hp
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
    subst p
    exact ⟨seen, hc, Nat.le_add_right _ _⟩
  | query_bind t f ih =>
    intro n hn L cache seen keys hc p hp
    rw [isQueryBoundP_query_bind_iff] at hn
    change p ∈ support ((localAnswer prims t >>= fun u => simulateQ (localAnswer prims) (f u)).run cache) at hp
    rw [StateT.run_bind, mem_support_bind_iff] at hp
    obtain ⟨⟨u, s⟩, hu, hp⟩ := hp
    have he := localAnswer_sound_entries prims cache t (u, s) hu
    by_cases ht : Fills CheckDomain t
    · have hnpos := hn.1.resolve_left (not_not.mpr ht)
      obtain ⟨q, hq, _⟩ := id ht
      have hs : SoundCache L s (insert q seen) keys := by
        constructor
        · intro tag label bits hL hk
          rcases he _ hk with h | h
          · exact Finset.mem_insert_of_mem (hc.1 _ _ _ hL h)
          · rw [hq] at h
            simp only [Option.toList_some, List.mem_singleton] at h
            exact h ▸ Finset.mem_insert_self _ _
        · intro key idx hk
          rcases he _ hk with h | h
          · exact (hc.2 _ _ h).imp_right Finset.mem_insert_of_mem
          · rw [hq] at h
            simp only [Option.toList_some, List.mem_singleton] at h
            exact Or.inr (h ▸ Finset.mem_insert_self _ _)
      have hu' := hn.2 u
      simp only [ht, ↓reduceIte] at hu'
      obtain ⟨seen', hs', hcard⟩ := ih u (n - 1) hu' L s _ keys hs p hp
      exact ⟨seen', hs', hcard.trans (by have := Finset.card_insert_le q seen; omega)⟩
    · have hs : SoundCache L s seen keys := by
        constructor
        · intro tag label bits hL hk
          rcases he _ hk with h | h
          · exact hc.1 _ _ _ hL h
          · exact absurd ⟨Query.coinKey tag label bits, by simpa using h, trivial⟩ ht
        · intro key idx hk
          rcases he _ hk with h | h
          · exact hc.2 _ _ h
          · exact absurd ⟨Query.expand key idx, by simpa using h, trivial⟩ ht
      have hu' := hn.2 u
      simp only [ht, ↓reduceIte] at hu'
      exact ih u n hu' L s seen keys hs p hp

end Covers

/-! ## The bound of one check against section 5.3 of the plan -/

end S9a

end ThresholdLeanXmssSecurity

end

end

section
set_option autoImplicit false
open OracleComp OracleSpec HashSig LeanXmss ThresholdLeanXmss
noncomputable section

end

end

section
set_option autoImplicit false
open OracleComp OracleSpec HashSig LeanXmss ThresholdLeanXmss
noncomputable section

end

end

section
set_option autoImplicit false
open OracleComp OracleSpec HashSig LeanXmss ThresholdLeanXmss
noncomputable section

end

end

section
set_option autoImplicit false
open OracleComp OracleSpec HashSig LeanXmss ThresholdLeanXmss
noncomputable section

end

end

section
set_option autoImplicit false
open OracleComp OracleSpec HashSig LeanXmss ThresholdLeanXmss Finset
noncomputable section

end

end

section

set_option autoImplicit false

open OracleComp OracleSpec HashSig LeanXmss ThresholdLeanXmss

noncomputable section

namespace ThresholdLeanXmssSecurity.RealNetworkE1b

open RealNetworkE1s RealNetworkE1r RealNetworkE1g

attribute [local instance] Classical.propDecidable inhabitedField
attribute [local irreducible] MonadAttach.support

variable {C : Committee} {E : Type}

/-! ## A call of `PRG` -/

/-- A call of the local oracles that is not a call of `PRG`. -/
def OtherCall : (LocalSpec C).Domain → Prop
  | .inr (.inr _) => False
  | _ => True

/-- A program with only calls of `PRG`. -/
def OnlyStreams {α : Type} (oa : OracleComp (LocalSpec C) α) : Prop :=
  IsQueryBoundP oa OtherCall 0

/-- Each call is a call of `PRG` or a call of `OtherCall`. -/
theorem stream_of_not_other (t : (LocalSpec C).Domain) (h : ¬ OtherCall t) : ∃ x : PrgInput C, t = .inr (.inr x) := by
  rcases t with n | q | x
  · exact (h trivial).elim
  · exact (h trivial).elim
  · exact ⟨x, rfl⟩

/-- A call that fills a cell of the four covered domains is not a call of `PRG`. -/
theorem other_of_fills (t : (LocalSpec C).Domain) (h : S9a.Fills S9a.CheckDomain t) : OtherCall t := by
  by_contra hn
  obtain ⟨x, rfl⟩ := stream_of_not_other t hn
  obtain ⟨q, hq, hd⟩ := h
  cases hq
  exact hd

/-- A digest call is not a call of `PRG`. -/
theorem other_of_digest (t : (LocalSpec C).Domain) (h : DigestQuery t) : OtherCall t := by
  by_contra hn
  obtain ⟨x, rfl⟩ := stream_of_not_other t hn
  simp [DigestQuery, digestSaltProjection] at h

namespace OnlyStreams

variable {α : Type} {oa : OracleComp (LocalSpec C) α}

/-- A program with only calls of `PRG` fills no cell of the four covered domains. -/
theorem fills (h : OnlyStreams oa) : IsQueryBoundP oa (S9a.Fills S9a.CheckDomain) 0 :=
  IsQueryBoundP.of_imp other_of_fills h

/-- A program with only calls of `PRG` makes no digest call. -/
theorem digest (h : OnlyStreams oa) : IsQueryBoundP oa DigestQuery 0 :=
  IsQueryBoundP.of_imp other_of_digest h

end OnlyStreams

/-! ## The known streams -/

section Streams

variable [Field E] [Algebra Bit E]

omit [Field E] [Algebra Bit E] in
/-- The known streams make no call of `P`, when a stream of the codec makes none. -/
theorem knownStreams_zero {R : Type} [Zero R] (P : (RoSpec C).Domain → Prop) (D : C.Coalition)
    (receivers : Finset C.Party) (codec : Codec C E R) (term : C.Term → HashOutput) (pair : C.Pair → HashOutput)
    (ρ idx count : ℕ) (hdraw : ∀ name key, IsQueryBoundP (codec.draw name key ρ idx count) P 0) :
    IsQueryBoundP (knownStreams D receivers codec term pair ρ idx count) P 0 := by
  have hterm := queryBound_mapM P (fun T => if KnownTo D.1 T ∧ ∃ i ∈ receivers, i ∉ D.1 ∧ i ∈ C.holders T then
    codec.draw (.term T) (term T) ρ idx count else pure fun _ => 0) 0 C.terms fun T _ => by
      split_ifs
      · exact hdraw _ _
      · exact isQueryBoundP_pure _ _ 0
  have hpair := queryBound_mapM P (fun j => C.parties.mapM fun i =>
    if h : j ∈ D.1 ∧ i ∉ D.1 ∧ i ∈ receivers then
      codec.draw (.pair (C.pairOf i j (fun e => h.2.1 (e ▸ h.1))))
        (pair (C.pairOf i j (fun e => h.2.1 (e ▸ h.1)))) ρ idx count
    else pure fun _ => 0) 0 C.parties fun j _ => by
      simpa using queryBound_mapM P (fun i =>
        if h : j ∈ D.1 ∧ i ∉ D.1 ∧ i ∈ receivers then
          codec.draw (.pair (C.pairOf i j (fun e => h.2.1 (e ▸ h.1))))
            (pair (C.pairOf i j (fun e => h.2.1 (e ▸ h.1)))) ρ idx count
        else pure fun _ => 0) 0 C.parties fun i _ => by
          split_ifs
          · exact hdraw _ _
          · exact isQueryBoundP_pure _ _ 0
  rw [Nat.mul_zero] at hterm hpair
  unfold knownStreams
  exact isQueryBoundP_bind (m := 0) hterm fun _ _ =>
    isQueryBoundP_bind (m := 0) hpair fun _ _ => isQueryBoundP_pure _ _ 0

omit [Field E] [Algebra Bit E] in
/-- The known streams of bits have only calls of `PRG`. -/
theorem knownStreams_bits_only (D : C.Coalition) (receivers : Finset C.Party) (term : C.Term → HashOutput)
    (pair : C.Pair → HashOutput) (ρ idx count : ℕ) :
    OnlyStreams (liftComp (knownStreams D receivers (bitCodec (E := E)) term pair ρ idx count) (LocalSpec C)) :=
  isQueryBoundP_liftComp_ro OtherCall _ (knownStreams_zero (fun t => OtherCall (.inr t)) D receivers bitCodec
    term pair ρ idx count fun name key =>
      isQueryBoundP_prgBits_zero (fun t => OtherCall (.inr t)) name key ρ idx count fun _ => id)

/-- The known streams of elements have only calls of `PRG`. -/
theorem knownStreams_elements_only (K : Constants C E) (D : C.Coalition) (receivers : Finset C.Party)
    (term : C.Term → HashOutput) (pair : C.Pair → HashOutput) (ρ idx count : ℕ) :
    OnlyStreams (liftComp (knownStreams D receivers (elementCodec K) term pair ρ idx count) (LocalSpec C)) :=
  isQueryBoundP_liftComp_ro OtherCall _ (knownStreams_zero (fun t => OtherCall (.inr t)) D receivers
    (elementCodec K) term pair ρ idx count fun name key => isQueryBoundP_bind (m := 0)
      (isQueryBoundP_prgBits_zero (fun t => OtherCall (.inr t)) name key ρ idx (elementBits * count) fun _ => id)
      fun _ _ => isQueryBoundP_pure _ _ 0)

end Streams

end ThresholdLeanXmssSecurity.RealNetworkE1b

end

end

section

set_option autoImplicit false

open OracleComp OracleSpec HashSig LeanXmss ThresholdLeanXmss

noncomputable section

namespace ThresholdLeanXmssSecurity.RealNetworkE1e

open RealNetworkE1s RealNetworkE1r RealNetworkE1g RealNetworkE1b RealNetworkE1o

attribute [local instance] Classical.propDecidable inhabitedField
attribute [local irreducible] MonadAttach.support

variable {C : Committee} {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] [SampleableType E]

omit [Fintype E] [DecidableEq E] [SampleableType E] in
/-- The known rows over `E` of a check have only calls of `PRG`. -/
theorem knownRowsE_only (K : Constants C E) (D : C.Coalition) (live : Finset C.Party)
    (term : C.Term → HashOutput) (pair : C.Pair → HashOutput) (Lc count : ℕ) :
    OnlyStreams (knownRowsE K D live term pair Lc count) := by
  unfold knownRowsE OnlyStreams
  rw [isQueryBoundP_map_iff]
  simpa using queryBound_mapM (OtherCall (C := C)) (fun n =>
    liftComp (knownStreams D live (elementCodec K) term pair (Lc + n) (checkStream (halvings count) n) 2)
      (LocalSpec C))
    0 (List.range (RealNetworkV3.checkLabels count)) fun n _ =>
      knownStreams_elements_only K D live term pair (Lc + n) _ 2

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] [SampleableType E] in
/-- The known row of the salts of a check has only calls of `PRG`. -/
theorem knownRowsB_only (D : C.Coalition) (live : Finset C.Party) (term : C.Term → HashOutput)
    (pair : C.Pair → HashOutput) (Lc count : ℕ) :
    OnlyStreams (knownRowsB (E := E) D live term pair Lc count) :=
  knownStreams_bits_only D live term pair _ 2 256

end ThresholdLeanXmssSecurity.RealNetworkE1e

end

end

/-- info: 'ThresholdLeanXmssSecurity.RealNetworkE1b.OnlyStreams.fills' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ThresholdLeanXmssSecurity.RealNetworkE1b.OnlyStreams.fills
