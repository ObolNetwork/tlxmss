module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Cost

/-!
# The charges of the forger of the setup

The charge of each call of the emulated setup, of the adversary and of an emulated operator, and the
cost of the world calls, of the private samples and of a vote.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open PFunctor.FreeM (costWith cost costWith_mono costWith_le_cost_add)

noncomputable section

namespace ThresholdLeanXmss.Dkg

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee}

/-! ## The charges -/

/-- The charge of a call of the emulated setup. A hash call costs one. -/
def setupCharge : SetupSpec.Domain → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- The charge of a call of the adversary in the world of the forger. A hash call costs one. -/
def advCharge (hs : OracleSpec ι) (C : Committee) : (unifSpec + StreamWorld hs C).Domain → ℕ
  | .inr (.inl _) => 1
  | _ => 0

/-- The charge of a local call of an emulated operator, `fwd x` for a hash call `x`. -/
def honestCharge (hs : OracleSpec ι) (C : Committee) (fwd : ι → ℕ) :
    (unifSpec + StreamWorld hs C).Domain → ℕ
  | .inr (.inl x) => fwd x
  | _ => 0

/-- The cost of the emulated setup. -/
abbrev SCost {α : Type} (m : SetupM C α) (k : α → ℕ∞) (B : ℕ∞) : Prop :=
  StCost (fun t => (setupCharge t : ℕ∞)) m k B

/-! ## The emulated setup in the monad of the forger -/

/-- A private sample costs nothing in the emulated setup. -/
theorem cost_liftM_prob {α : Type} (p : ProbComp α) :
    cost (fun t => (setupCharge t : ℕ∞)) (liftM p : OracleComp SetupSpec α) ≤ 0 := by
  induction p using OracleComp.inductionOn with
  | pure a => exact cost_pure_le _ _ _
  | query_bind t k ih =>
    have e : (liftM (liftM (OracleSpec.query t) >>= k : ProbComp α) : OracleComp SetupSpec α) =
        (liftM (SetupSpec.query (.inl t)) : OracleComp SetupSpec _) >>= fun u =>
          (liftM (k u) : OracleComp SetupSpec α) := by
      simp only [liftM, monadLift_bind]
      rfl
    rw [e]
    exact (cost_bind_le_add (n := 0) (m := 0)
      ((cost_query_le (c := fun t => (setupCharge t : ℕ∞)) _).trans (by simp [setupCharge]))
        ih).trans (by simp)

/-- A private sample of an emulated operator costs nothing. -/
theorem cost_liftComp_honest (fwd : ι → ℕ) {α : Type} (p : ProbComp α) :
    cost (fun t => (honestCharge hs C fwd t : ℕ∞)) (liftComp p (unifSpec + StreamWorld hs C))
      ≤ 0 := by
  induction p using OracleComp.inductionOn with
  | pure a => exact cost_pure_le _ _ _
  | query_bind t k ih =>
    have e : liftComp (liftM (OracleSpec.query t) >>= k) (unifSpec + StreamWorld hs C) =
        (liftM ((unifSpec + StreamWorld hs C).query (.inl t)) :
          OracleComp (unifSpec + StreamWorld hs C) _) >>= fun u =>
            liftComp (k u) (unifSpec + StreamWorld hs C) := by
      rw [liftComp_bind]
      rfl
    rw [e]
    exact (cost_bind_le_add (n := 0) (m := 0)
      ((cost_query_le (c := fun t => (honestCharge hs C fwd t : ℕ∞)) _).trans
        (by simp [honestCharge])) ih).trans (by simp)

/-! ## The worlds -/

section World

variable (w : ForgerWorld hs C) (fwd : ι → ℕ)

/-- The calls of world `w` cost nothing for coins, at most one for a hash call of the adversary,
and at most `fwd x` for a hash call `x` of an emulated operator. -/
def WorldCost : Prop :=
  (∀ b n s, cost (fun t => (setupCharge t : ℕ∞)) ((w.call b (.inl n)).run s) ≤ 0) ∧
  (∀ x s, cost (fun t => (setupCharge t : ℕ∞)) ((w.call true (.inr x)).run s) ≤ 1) ∧
  (∀ x s, cost (fun t => (setupCharge t : ℕ∞)) ((w.call false (.inr x)).run s) ≤ fwd x)

theorem streamCall_stream_cost (b : Bool) (x : StreamInput C) :
    SCost (w.streamCall b (.inr (.inr x))) (fun _ => 0) 0 := fun s => by
  change cost _ ((w.streamCall b (.inr (.inr x))).run s) ≤ 0
  simp only [ForgerWorld.streamCall, StateT.run_mk]
  exact (cost_bind_le_add (cost_liftM_prob _) fun p => by
    rcases p with ⟨y, streams⟩
    exact cost_pure_le _ _ 0).trans (by simp)

variable {w fwd}

private theorem streamCall_true_cost (hw : WorldCost w fwd) (t : (unifSpec + StreamWorld hs C).Domain) :
    SCost (w.streamCall true t) (fun _ => 0) (advCharge hs C t) := by
  rcases t with n | x | x
  · exact fun s => (hw.1 true n s).trans zero_le
  · exact fun s => (hw.2.1 x s).trans (by simp [advCharge])
  · exact (streamCall_stream_cost w true x).mono (fun _ => le_rfl) zero_le

private theorem streamCall_false_cost (hw : WorldCost w fwd) (t : (unifSpec + StreamWorld hs C).Domain) :
    SCost (w.streamCall false t) (fun _ => 0) (honestCharge hs C fwd t) := by
  rcases t with n | x | x
  · exact fun s => (hw.1 false n s).trans zero_le
  · exact fun s => (hw.2.2 x s).trans (by simp [honestCharge])
  · exact (streamCall_stream_cost w false x).mono (fun _ => le_rfl) zero_le

theorem roles_adversary_cost (hw : WorldCost w fwd) {β : Type}
    (oa : OracleComp (unifSpec + StreamWorld hs C) β) (k : β → ℕ∞) :
    SCost (w.roles.adversary oa) k (costWith (fun t => (advCharge hs C t : ℕ∞)) oa k) :=
  StCost.simulateQ _ _ (streamCall_true_cost hw) k oa

theorem roles_honest_cost (hw : WorldCost w fwd) {β : Type}
    (oa : OracleComp (unifSpec + StreamWorld hs C) β) (k : β → ℕ∞) :
    SCost (w.roles.honest oa) k (costWith (fun t => (honestCharge hs C fwd t : ℕ∞)) oa k) :=
  StCost.simulateQ _ _ (streamCall_false_cost hw) k oa

end World

section Forger

variable {E : Type} [Field E] [Algebra Bit E] (K : Constants C E) (circuits : Circuits)
  (settings : Settings) (runLimit : ℕ) (D : Coalition C)

/-! ## The runs of the trees -/

section Runs

variable {w : ForgerWorld hs C} {fwd : ι → ℕ} (hw : WorldCost w fwd)
  (A : NetAdversary (StreamWorld hs C) C E) (step : ℕ)
  (hround : ∀ state sent, cost (fun t => (advCharge hs C t : ℕ∞)) (A.round state sent) ≤ step)

omit [Field E] [Algebra Bit E] in
include hw hround in
/-- A vote costs one round of the adversary when the votes of the emulated operators forward no
call. -/
theorem voteRound_cost (state : A.State)
    (vote : C.Party → Option (OracleComp (unifSpec + StreamWorld hs C) Seed))
    (hvote : ∀ j v, vote j = some v → cost (fun t => (honestCharge hs C fwd t : ℕ∞)) v ≤ 0)
    (R : ℕ∞) :
    SCost (voteRound w.roles D A state vote) (fun _ => R) (step + R) := by
  unfold voteRound
  refine StCost.bind (K := fun _ => step + R)
    (((StCost.sequenceFin (fun _ => 0) _ (fun _ => 0) fun j => ?_).frame (step + R)).mono
      (fun _ => le_of_eq (by rw [Finset.sum_const_zero, zero_add]))
      (le_of_eq (by rw [Finset.sum_const_zero, zero_add]))) fun honest => ?_
  · split
    · rename_i v hv
      split_ifs
      · exact StCost.pure _ _
      · exact (roles_honest_cost hw _ _).mono (fun _ => le_rfl) (cost_map_le _ (hvote j v hv))
    · exact StCost.pure _ _
  refine StCost.bind (K := fun _ => R) ((roles_adversary_cost hw _ _).mono (fun _ => le_rfl)
    ((costWith_le_cost_add _ _).trans (add_le_add (hround _ _) iSup_const_le))) fun r => ?_
  exact StCost.pure _ _

end Runs

/-! ## The seed generation and the setup -/

theorem stCost_of_cost {σ κ κ' β : Type} {spec : OracleSpec.{0, 0} κ}
    {spec' : OracleSpec.{0, 0} κ'} {c : κ → ℕ∞} {m : StateT σ (OracleComp spec) β}
    {c' : κ' → ℕ∞} {oa : OracleComp spec' β} {b X : ℕ∞}
    (h : ∀ k, StCost c m k (costWith c' oa k)) (hb : cost c' oa ≤ b) :
    StCost c m (fun _ => X) (b + X) :=
  (h _).mono (fun _ => le_rfl) ((costWith_le_cost_add _ _).trans (add_le_add hb iSup_const_le))

end Forger

end ThresholdLeanXmss.Dkg
