module

public import ThresholdLeanXmssDkg.Proofs.Mpc.QueryBounds

/-!
# Cached oracle calls without coins

A hash or stream call at a cached input returns its stored value. The lifted PRF makes no coin
call.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
  {C : Committee} {E : Type} {P : Type}

/-! ## Computations with no coin -/

variable (hs) (C) in
/-- A query of the proof world that is not a coin. -/
def IsNoCoin : (unifSpec + StreamWorld hs C).Domain → Prop
  | .inl _ => False
  | _ => True

/-- A call that is not a coin caches its result. In each larger world it reads that result. -/
theorem worldImpl_cached {t : (unifSpec + StreamWorld hs C).Domain} (ht : IsNoCoin hs C t)
    {w : World hs C} {p : (unifSpec + StreamWorld hs C).Range t × World hs C}
    (h : p ∈ support ((worldImpl t).run w)) (w' : World hs C) (le : p.2 ≤ w') :
    (worldImpl t).run w' = pure (p.1, w') := by
  rcases t with n | x | y
  · exact ht.elim
  · obtain ⟨_, hpx⟩ := worldHash_support h
    have e : (worldImpl (C := C) (.inr (.inl x))).run w' =
        (fun r => (r.1, (r.2, w'.2))) <$> (hs.randomOracle x).run w'.1 := rfl
    rw [e, QueryImpl.withCaching_run_some _ (le.1 hpx), map_pure]
  · have e : ∀ w₀ : World hs C, (worldImpl (hs := hs) (.inr (.inr y))).run w₀ =
        (fun r => (r.1, (w₀.1, r.2))) <$> ((StreamInput C →ₒ Bit).randomOracle y).run w₀.2 :=
      fun _ => rfl
    have hpy : p.2.2 y = some p.1 := by
      rw [e] at h
      cases hc : w.2 y with
      | none =>
        rw [QueryImpl.withCaching_run_none _ hc] at h
        simp only [support_map, Set.mem_image] at h
        obtain ⟨r, ⟨u, _, rfl⟩, rfl⟩ := h
        exact QueryCache.cacheQuery_self _ _ _
      | some v =>
        rw [QueryImpl.withCaching_run_some _ hc] at h
        simp only [map_pure, support_pure, Set.mem_singleton_iff] at h
        subst h
        exact hc
    rw [e, QueryImpl.withCaching_run_some _ (le.2 hpy), map_pure]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Lifting a computation that uses only hash queries introduces no coin call. -/
theorem noCoin_liftStreams {α : Type} {oa : OracleComp (unifSpec + hs) α}
    (h : AllQueriesSatisfy oa (IsHashOnly hs)) :
    AllQueriesSatisfy (Dkg.liftStreams (C := C) oa) (IsNoCoin hs C) :=
  (allQueries_liftStreams h).mono fun t ht => by
    rcases t with n | x | y
    · exact ht.elim
    · trivial
    · exact ht.elim

end ThresholdLeanXmss.Mpc

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

section

attribute [local instance] Classical.propDecidable

variable {C : Committee} {E : Type}

variable [fieldE : Field E] [bitAlgebra : Algebra Bit E] [finiteField : Fintype E] [fieldDecEq : DecidableEq E] (K : Constants C E)

/-! ## The calls of the honest operators have no coin -/

section NoCoin

variable (aes : Aes) (D : Coalition C)

/-- The PRF of the hidden hash makes no coin call. -/
theorem noCoin_prf (seed : Seed) (x : Tsig.Point) :
    AllQueriesSatisfy ((hiddenHash (romHash C aes) D).prf seed x) (IsNoCoin HashSpec C) :=
  noCoin_liftStreams ((romHash_hashOnly aes).2 seed x)

end NoCoin

end

section

attribute [local instance low] Classical.propDecidable

variable {C : Committee} {E : Type}

variable [Field E] [Algebra Bit E] (K : Constants C E)

/-! ## The cached values of one run -/

/-- Lifting into the stream world commutes with mapping the result. -/
theorem liftStreams_map {α β : Type} (f : α → β) (oa : OracleComp (unifSpec + HashSpec) α) :
    Dkg.liftStreams (C := C) (f <$> oa) = f <$> Dkg.liftStreams (C := C) oa := by
  simp [Dkg.liftStreams]

end

end ThresholdLeanXmss.Mpc
