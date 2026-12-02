module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.TransferBound
public import EthLib.Cryptography.Proofs.HashSig.Permutation
public import VCVio.OracleComp.MapLens

/-!
# The transfer of the threshold game to the random-permutation model

This file adapts `advantage_randomPermutationModel_le` of EthLib
`Cryptography/Proofs/SufCma/Indifferentiability.lean` and
`stronglyUnforgeable_randomPermutationModel_of_randomOracleModel` of EthLib
`Cryptography/Proofs/HashSig/Permutation.lean`, both at `48a333a41`, from `SufCma.game` to
`Tsig.game`. The composition is Theorem 3.1 of Ristenpart, Shacham and
Shrimpton (Eurocrypt 2011), Section 3. It holds because `Tsig.game` is single-stage. `gameTransfer`
proves `GameTransfer`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction

namespace Transfer

open OracleComp OracleSpec ENNReal PFunctor.FreeM
open EthLib.Cryptography EthLib.Cryptography.LazyPermutation EthLib.Cryptography.Indifferentiability
open EthLib.Cryptography.SufCma (IsHashCall hashCharge randomOracleModel randomPermutationModel
  prEvent_runIn_randomPermutationModel runIn_randomOracleModel)
open Tsig (OperatorSpec)

variable {A Msg Dg : Type} [FinEnum A] [DecidableEq Msg] [SampleableType Dg] {C : Committee} {SecretKey : Type}

/-! ## The hybrid world -/

/-- The hybrid oracles: coins, then the hash beside the permutation. -/
abbrev HybridSpec (A Msg Dg : Type) := unifSpec + ((Msg →ₒ Dg) + PermSpec A)

/-- The scheme's coin and hash queries, asked among the hybrid oracles. -/
def schemeLens (A Msg Dg : Type) :
    PFunctor.Lens (unifSpec + (Msg →ₒ Dg)).toPFunctor (HybridSpec A Msg Dg).toPFunctor where
  toFunA
    | .inl n => .inl n
    | .inr m => .inr (.inl m)
  toFunB
    | .inl _ => id
    | .inr _ => id

/-- The adversary's coin and permutation queries, asked among the hybrid oracles. -/
def permLens (A Msg Dg : Type) :
    PFunctor.Lens (unifSpec + PermSpec A).toPFunctor (HybridSpec A Msg Dg).toPFunctor where
  toFunA
    | .inl n => .inl n
    | .inr t => .inr (.inr t)
  toFunB
    | .inl _ => id
    | .inr _ => id

/-- The adversary's queries with its queries to the operators, asked among the hybrid oracles and
the operators. -/
def adversaryLens (A Msg Dg : Type) (C : Committee) :
    PFunctor.Lens ((unifSpec + PermSpec A) + OperatorSpec C).toPFunctor
      (HybridSpec A Msg Dg + OperatorSpec C).toPFunctor where
  toFunA
    | .inl (.inl n) => .inl (.inl n)
    | .inl (.inr t) => .inl (.inr (.inr t))
    | .inr request => .inr request
  toFunB
    | .inl (.inl _) => id
    | .inl (.inr _) => id
    | .inr _ => id

/-- The hybrid oracles, read in the order of a game of indifferentiability. -/
def gameLens (A Msg Dg : Type) :
    PFunctor.Lens (HybridSpec A Msg Dg).toPFunctor (GameSpec A Msg Dg).toPFunctor where
  toFunA
    | .inl n => .inl (.inl n)
    | .inr (.inl m) => .inr m
    | .inr (.inr t) => .inl (.inr t)
  toFunB
    | .inl _ => id
    | .inr (.inl _) => id
    | .inr (.inr _) => id

/-- The hybrid oracles answered over the permutation: the hash by `impl`, the rest as asked. -/
def hybridImpl (impl : QueryImpl (unifSpec + (Msg →ₒ Dg)) (OracleComp (unifSpec + PermSpec A))) :
    QueryImpl (HybridSpec A Msg Dg) (OracleComp (unifSpec + PermSpec A))
  | .inl n => impl (.inl n)
  | .inr (.inl m) => impl (.inr m)
  | .inr (.inr t) => liftM ((unifSpec + PermSpec A).query (.inr t))

/-- The check of a scheme over other oracles is the check with its queries answered by `φ`. -/
theorem checkForgery_mapOracles {ι ι' : Type} {hs : OracleSpec ι} {hs' : OracleSpec ι'}
    (φ : QueryImpl (unifSpec + hs) (OracleComp (unifSpec + hs'))) (scheme : Tsig.Scheme hs C SecretKey)
    (out : Tsig.PublicOutput) (sk : SecretKey) (y : Tsig.Forgery × QueryLog (OperatorSpec C)) :
    Tsig.checkForgery (mapOracles scheme φ) out sk y = simulateQ φ (Tsig.checkForgery scheme out sk y) := by
  have h := run_simulateQ_checkForgery (φ.liftTarget (StateT Unit (OracleComp (unifSpec + hs')))) scheme
    (mapOracles scheme φ) (fun pk message signature s => run_simulateQ_liftTarget_unit φ _ s)
    (fun sk leafIndex message s => run_simulateQ_liftTarget_unit φ _ s) out sk y ()
  rw [run_simulateQ_liftTarget_unit] at h
  have h' := congrArg (Prod.fst <$> ·) h
  simpa only [Functor.map_map, id_map'] using h'.symm

/-- A random-oracle bound of the threshold game holds in the random-permutation model, up to
indifferentiability. The hash `H` over `π` is indifferentiable from a random oracle with bound
`ε` on the cost. The scheme's hash calls run as `impl`, which returns `H π m` over each fixed
permutation `π`. `KeyGen`, each answer and the whole check cost at most `K`, `S` and `V`. An
adversary makes at most `q` permutation calls of its own and `maxRequests` queries to the
operators. -/
theorem advantage_randomPermutationModel_le {H : (A → A) → Msg → Dg} {hashCost : Msg → ℕ}
    {ε : ℕ → ℝ≥0∞} (hind : Indifferentiable H hashCost ε)
    (impl : QueryImpl (unifSpec + (Msg →ₒ Dg)) (OracleComp (unifSpec + PermSpec A)))
    (hcoin : ∀ n, impl (.inl n) = liftM ((unifSpec + PermSpec A).query (.inl n)))
    (hhash : ∀ (π : Equiv.Perm A) m, simulateQ (permImpl π) (impl (.inr m)) = pure (H π m))
    (scheme : Tsig.Scheme (Msg →ₒ Dg) C SecretKey) {maxRequests slack bits K S V : ℕ}
    (hrom : Tsig.StronglyUnforgeable scheme (randomOracleModel (Msg →ₒ Dg)) maxRequests slack bits)
    (hK : IsChargeBound scheme.keyGen (hashCharge (hs := Msg →ₒ Dg) hashCost) K)
    (hS : ∀ sk request, IsChargeBound (scheme.answer sk request) (hashCharge (hs := Msg →ₒ Dg) hashCost) S)
    (hV : ∀ out sk y, IsChargeBound (Tsig.checkForgery scheme out sk y) (hashCharge (hs := Msg →ₒ Dg) hashCost) V)
    (adversary : Tsig.Adversary (PermSpec A) C) {q : ℕ}
    (hq : ∀ out, IsQueryBoundP (adversary.main out) (Tsig.IsAdversaryHash (PermSpec A) C) q)
    (hn : ∀ out, IsQueryBoundP (adversary.main out) (Tsig.IsAdversaryRequest (PermSpec A) C) maxRequests) :
    Tsig.advantage (mapOracles scheme impl) (randomPermutationModel A) adversary ≤
      ((q : ℝ≥0∞) + slack) * (2 : ℝ≥0∞)⁻¹ ^ bits + ε (K + (q + maxRequests * S) + V) := by
  -- The scheme and the adversary among the hybrid oracles, and their game.
  let schemeH := mapOracles scheme (QueryImpl.comapLens (QueryImpl.id' _) (schemeLens A Msg Dg))
  let adversaryH := Adversary.mapOracles (QueryImpl.comapLens (QueryImpl.id' _) (permLens A Msg Dg)) adversary
  let gameH := Tsig.game schemeH adversaryH
  -- The adversary among the hybrid oracles is the adversary with its queries renamed.
  have hmainH : ∀ out, adversaryH.main out = (adversary.main out).mapLens (adversaryLens A Msg Dg C) := by
    intro out
    simp only [adversaryH, Adversary.mapOracles]
    rw [mapLens_eq_simulateQ]
    congr 1
    funext t
    rcases t with ((n | t) | request) <;>
      simp [QueryImpl.addLift, adversaryLens, permLens, QueryImpl.comapLens] <;> rfl
  -- The adversary among the hybrid oracles makes the queries to the operators of the adversary.
  have hnH : ∀ out, IsQueryBoundP (adversaryH.main out)
      (Tsig.IsAdversaryRequest ((Msg →ₒ Dg) + PermSpec A) C) maxRequests := by
    have hpA : (fun t => Tsig.IsAdversaryRequest ((Msg →ₒ Dg) + PermSpec A) C
        ((adversaryLens A Msg Dg C).toFunA t)) = Tsig.IsAdversaryRequest (PermSpec A) C := by
      funext t
      rcases t with ((n | t) | request) <;> rfl
    intro out
    rw [hmainH]
    exact IsQueryBoundP.mapLens _ (by simp only [hpA]; exact hn out)
  -- The real world: the hybrid game read as a game of indifferentiability.
  have hreal : Tsig.advantage (mapOracles scheme impl) (randomPermutationModel A) adversary =
      Indifferentiability.realProb H (gameH.mapLens (gameLens A Msg Dg)) := by
    -- The game over the permutation is the hybrid game with its hash calls run by `impl`.
    have hgame : Tsig.game (mapOracles scheme impl) adversary = simulateQ (hybridImpl impl) gameH := by
      have hH : hybridImpl impl ∘ₛ QueryImpl.comapLens (QueryImpl.id' _) (schemeLens A Msg Dg) = impl := by
        funext t
        rcases t with n | m <;> simp [hybridImpl, schemeLens, QueryImpl.comapLens]
      have hP : hybridImpl impl ∘ₛ QueryImpl.comapLens (QueryImpl.id' _) (permLens A Msg Dg) =
          QueryImpl.id' _ := by
        funext t
        rcases t with n | t <;> simp [hybridImpl, permLens, QueryImpl.comapLens, hcoin]
      simp only [gameH, schemeH, adversaryH]
      rw [simulateQ_game, mapOracles_mapOracles, Adversary.mapOracles_mapOracles, hH, hP,
        Adversary.mapOracles_id']
    -- Over a fixed permutation, both worlds answer each hybrid query alike.
    have himpl : ∀ π : Equiv.Perm A, permImpl π ∘ₛ hybridImpl impl =
        QueryImpl.comapLens (realImpl H π) (gameLens A Msg Dg) := by
      intro π
      funext t
      rcases t with n | m | t
      · simp [hybridImpl, gameLens, QueryImpl.comapLens, hcoin, realImpl]
        rfl
      · simp only [QueryImpl.apply_compose, hybridImpl]
        rw [hhash]
        simp [gameLens, QueryImpl.comapLens, realImpl]
        rfl
      · simp [hybridImpl, gameLens, QueryImpl.comapLens, realImpl]
        rfl
    rw [Tsig.advantage, prEvent_runIn_randomPermutationModel, hgame]
    unfold Indifferentiability.realProb
    simp only [OracleComp.simulateQ_mapLens, ← himpl, QueryImpl.simulateQ_compose]
  -- The cost of the hybrid game.
  have hcost : WithinCost hashCost (gameH.mapLens (gameLens A Msg Dg)) (K + (q + maxRequests * S) + V) := by
    -- A hybrid query costs what it costs read as a query of a game of indifferentiability.
    let c : (HybridSpec A Msg Dg).Domain → ℕ := fun t => queryCost hashCost ((gameLens A Msg Dg).toFunA t)
    have hcH : c ∘ (schemeLens A Msg Dg).toFunA = hashCharge (hs := Msg →ₒ Dg) hashCost := by
      funext t
      rcases t with n | m <;> rfl
    have hscheme : ∀ {α : Type} (oa : OracleComp (unifSpec + (Msg →ₒ Dg)) α) (B : ℕ),
        IsChargeBound oa (hashCharge (hs := Msg →ₒ Dg) hashCost) B →
          IsChargeBound (simulateQ (QueryImpl.comapLens (QueryImpl.id' _) (schemeLens A Msg Dg)) oa) c B := by
      intro α oa B h
      rw [← mapLens_eq_simulateQ]
      exact IsChargeBound.mapLens _ (hcH ▸ h)
    have hcA : adversaryCharge (C := C) c ∘ (adversaryLens A Msg Dg C).toFunA =
        fun t => if Tsig.IsAdversaryHash (PermSpec A) C t then 1 else 0 := by
      funext t
      rcases t with ((n | t) | request) <;> rfl
    have hc : IsChargeBound gameH c (K + (q + maxRequests * S) + V) := by
      refine isChargeBound_game c schemeH adversaryH (hscheme _ _ hK)
        (fun sk request => hscheme _ _ (hS sk request))
        (fun out sk y => by rw [checkForgery_mapOracles]; exact hscheme _ _ (hV out sk y)) (fun out => ?_)
        (fun out => ?_)
      · rw [hmainH]
        exact IsChargeBound.mapLens _ (hcA ▸ (isQueryBoundP_iff_isChargeBound _ _ _).1 (hq out))
      · exact hnH out
    exact (isChargeBound_iff_isRollBound_nat _ _ _).1 (IsChargeBound.mapLens _ hc)
  -- The ideal world: every simulator turns the hybrid game into the game of an adversary.
  have hideal : ∀ (σ : Type) (s₀ : σ) (Sim : QueryImpl (PermSpec A) (StateT σ (OracleComp (RomSpec Msg Dg)))),
      AsksOnce Sim → romProb (romGame Sim s₀ (gameH.mapLens (gameLens A Msg Dg))) ≤
        ((q : ℝ≥0∞) + slack) * (2 : ℝ≥0∞)⁻¹ ^ bits := by
    intro σ s₀ Sim hSim
    -- The simulator on the hybrid game, through the order of a game of indifferentiability.
    let ψ := QueryImpl.comapLens (idealImpl Sim) (gameLens A Msg Dg)
    -- The scheme's queries reach the random oracle unchanged, and keep the simulator's state.
    have hlift : ∀ {α : Type} (oa : OracleComp (unifSpec + (Msg →ₒ Dg)) α) (s : σ),
        (simulateQ ψ (simulateQ (QueryImpl.comapLens (QueryImpl.id' _) (schemeLens A Msg Dg)) oa)).run s =
          (·, s) <$> oa := by
      intro α oa s
      have hstep : ∀ t s, ((ψ ∘ₛ QueryImpl.comapLens (QueryImpl.id' _) (schemeLens A Msg Dg)) t).run s =
          (·, s) <$> (liftM ((unifSpec + (Msg →ₒ Dg)).query t) : OracleComp (RomSpec Msg Dg) _) := by
        rintro (n | m) s <;> simp [ψ, idealImpl, gameLens, schemeLens, QueryImpl.comapLens]
      rw [← QueryImpl.simulateQ_compose]
      generalize ψ ∘ₛ QueryImpl.comapLens (QueryImpl.id' _) (schemeLens A Msg Dg) = φ at hstep
      induction oa using OracleComp.inductionOn generalizing s with
      | pure x => simp
      | query_bind t k ih =>
        rw [simulateQ_query_bind, StateT.run_bind]
        simp [hstep, ih]
    have hgame : romGame Sim s₀ (gameH.mapLens (gameLens A Msg Dg)) =
        Tsig.game scheme (Adversary.route ψ s₀ adversaryH) := by
      rw [romGame, OracleComp.simulateQ_mapLens]
      exact run'_simulateQ_game ψ s₀ schemeH scheme (hlift _) (fun sk request => hlift _)
        (fun pk message signature => hlift _) (fun sk leafIndex message => hlift _) adversaryH
    -- Each hash or permutation call of the adversary asks the random oracle at most once.
    have hψ : ∀ t s, IsQueryBoundP ((ψ t).run s) (IsHashCall (Msg →ₒ Dg))
        (if (fun t : (HybridSpec A Msg Dg).Domain => t.isRight = true) t then 1 else 0) := by
      rintro (n | m | t) s
      · simp [ψ, idealImpl, gameLens, IsHashCall]
      · simp [ψ, idealImpl, gameLens]
      · simp [ψ, idealImpl, gameLens]
        exact hSim t s
    have hqH : ∀ out, IsQueryBoundP (adversaryH.main out)
        (IsMarkedQuery (C := C) (fun t : (HybridSpec A Msg Dg).Domain => t.isRight = true)) q := by
      have hp : (fun t => IsMarkedQuery (C := C) (fun t : (HybridSpec A Msg Dg).Domain => t.isRight = true)
          ((adversaryLens A Msg Dg C).toFunA t)) = Tsig.IsAdversaryHash (PermSpec A) C := by
        funext t
        rcases t with ((n | t) | request) <;> simp [IsMarkedQuery, adversaryLens, Tsig.IsAdversaryHash]
      intro out
      rw [hmainH]
      exact IsQueryBoundP.mapLens _ (by simp only [hp]; exact hq out)
    rw [hgame, romProb, ← runIn_randomOracleModel]
    exact hrom q _ (isQueryBoundP_route ψ s₀ _ hψ adversaryH hqH) (isQueryBoundP_route_request ψ s₀ adversaryH hnH)
  rw [hreal]
  exact realProb_le_of_romProb_le hind hcost hideal

end Transfer

section

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography EthLib.Cryptography.Sponge
open EthLib.Cryptography.HashSig (HashSpec keccakImpl keccakOutput_indifferentiable simulateQ_permImpl_keccakImpl)
open EthLib.Cryptography.Hash.Keccak (State spongeIndiffBound_le)

/-- For `bits ≤ 128` and block bounds `K`, `S`, `V` with `K + maxRequests * S + V ≤ 2^128`, a
random-oracle bound of `G^tsig` holds in the random-permutation model of Keccak-f[1600] with one
more unit of slack. The routed adversary keeps both budgets, with one simulator state for the
run. -/
theorem gameTransfer : GameTransfer := by
  intro C SecretKey scheme maxRequests slack bits K S V hbits hrom hK hS hV hsmall q adversary hq hn
  rcases le_or_gt q (2 ^ 128) with hcap | hcap
  · have h := Transfer.advantage_randomPermutationModel_le keccakOutput_indifferentiable keccakImpl
      (fun _ => rfl) simulateQ_permImpl_keccakImpl scheme hrom hK hS hV adversary hq hn
    -- The game costs at most `2^129`: the scheme at most `2^128`, the adversary at most `2^128`.
    have hN : K + (q + maxRequests * S) + V ≤ 2 ^ 129 := by
      rw [show 129 = 128 + 1 from rfl, pow_succ]
      generalize (2 : ℕ) ^ 128 = M at hcap hsmall ⊢
      omega
    refine h.trans ((add_le_add le_rfl (spongeIndiffBound_le hN hbits)).trans_eq ?_)
    push_cast
    ring
  · -- Past `2^128` calls the bound is at least 1, which bounds every chance.
    refine (prEvent_le_one _).trans ?_
    have hq1 : (1 : ℝ≥0∞) ≤ (q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ bits := by
      have h2 : ((2 ^ bits : ℕ) : ℝ≥0∞) ≤ q := by
        exact_mod_cast (Nat.pow_le_pow_right (by norm_num) hbits).trans hcap.le
      calc (1 : ℝ≥0∞) = (2 : ℝ≥0∞) ^ bits * (2 : ℝ≥0∞)⁻¹ ^ bits := by
            rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
        _ ≤ (q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ bits := by
            gcongr
            exact_mod_cast h2
    exact hq1.trans (by gcongr; exact le_self_add)

end

end ThresholdLeanXmss.Reduction
