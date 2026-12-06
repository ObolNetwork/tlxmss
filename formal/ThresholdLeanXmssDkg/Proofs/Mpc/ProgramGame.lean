module

public import ThresholdLeanXmssDkg.Proofs.Mpc.NoUse
public import ThresholdLeanXmssDkg.Proofs.Mpc.StreamOnly

/-!
# The initial cut of the closed game

The real or emulated ceremony phase starts from the corresponding cut of the seeded operators.
Transport bounds compose across continuations with equal event probabilities.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open ThresholdLeanXmss.Mpc (Transports)
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {C : Committee} {E : Type} {P : Type}

/-! ## The rules of `Transports` that the game needs -/

/-- The sequence rule with a bound on the sum of the errors. -/
theorem transports_bind_le {α β γ δ : Type} {ε ε' ε'' : ℝ≥0∞} {R : α → β → Prop}
    {S : γ → δ → Prop} {x : ProbComp α} {y : ProbComp β} {f : α → ProbComp γ}
    {g : β → ProbComp δ} (hx : Transports ε R x y)
    (hf : ∀ a b, R a b → Transports ε' S (f a) (g b)) (h : ε + ε' ≤ ε'') :
    Transports ε'' S (x >>= f) (y >>= g) :=
  Mpc.transports_mono h (fun _ _ h => h) (Mpc.transports_bind ε ε' R S x y f g hx hf)

/-- Two computations with the same law transport along equality, with no error. -/
theorem transports_of_prEvent_eq {α : Type} {x y : ProbComp α}
    (h : ∀ a, Pr{let z ← x}[z = a] = Pr{let z ← y}[z = a]) : Transports 0 (· = ·) x y := by
  intro p q hpq
  rw [add_zero]
  have e : Pr{let z ← x}[p z] = Pr{let z ← y}[p z] := by
    rw [prEvent_eq_tsum_ite, prEvent_eq_tsum_ite]
    exact tsum_congr fun a => by rw [h a]
  rw [e]
  exact prEvent_mono y p q fun a => hpq a a rfl

/-- A transport along equality, and then a transport. -/
theorem transports_trans_eq {α β : Type} {ε : ℝ≥0∞} {S : α → β → Prop} {x y : ProbComp α}
    {z : ProbComp β} (h₁ : Transports 0 (· = ·) x y) (h₂ : Transports ε S y z) :
    Transports ε S x z := fun p q hpq =>
  calc Pr{let a ← x}[p a] ≤ Pr{let a ← y}[p a] + 0 := h₁ p p fun _ _ h ha => h ▸ ha
    _ = Pr{let a ← y}[p a] := add_zero _
    _ ≤ Pr{let b ← z}[q b] + ε := h₂ p q hpq

/-! ## The phase of one dealing -/

section Phase

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The rounds do not use the start of the adversary. -/
private theorem executeRounds_start {κ κ' : Type} {spec : OracleSpec κ} {m : Type → Type} [Monad m]
    {G : OracleSpec κ'} {α : Type} (Ro : Roles spec m) (D : Coalition C) (S : Type)
    (st₁ st₂ : OracleComp (unifSpec + spec) S)
    (r : S → (C.Party → C.Party → Option (Msg E)) →
      OracleComp (unifSpec + spec) (S × (C.Party → C.Party → Option (Msg E)))) :
    ∀ (fuel : ℕ) (state : S) (steps : C.Party → Step spec C E G α),
      executeRounds Ro D ⟨S, st₁, r⟩ fuel state steps =
        executeRounds Ro D ⟨S, st₂, r⟩ fuel state steps
  | 0, _, _ => rfl
  | fuel + 1, state, steps => by
    have hs : stepRound Ro D ⟨S, st₁, r⟩ state steps = stepRound Ro D ⟨S, st₂, r⟩ state steps :=
      rfl
    simp only [executeRounds, hs]
    split_ifs
    · rfl
    · refine bind_congr fun z => ?_
      rcases z with ⟨state', steps', _⟩
      exact executeRounds_start Ro D S st₁ st₂ r fuel state' steps'

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A phase does not use the start of the adversary. -/
private theorem executePhase_start {κ κ' : Type} {spec : OracleSpec κ} {m : Type → Type} [Monad m]
    {G : OracleSpec κ'} {α : Type} (Ro : Roles spec m) (D : Coalition C) (S : Type)
    (st₁ st₂ : OracleComp (unifSpec + spec) S)
    (r : S → (C.Party → C.Party → Option (Msg E)) →
      OracleComp (unifSpec + spec) (S × (C.Party → C.Party → Option (Msg E))))
    (fuel : ℕ) (state : S) (program : C.Party → PartyM spec C E G α) :
    executePhase Ro D ⟨S, st₁, r⟩ fuel state program =
      executePhase Ro D ⟨S, st₂, r⟩ fuel state program := by
  unfold executePhase
  exact bind_congr fun steps => executeRounds_start Ro D S st₁ st₂ r fuel state steps

/-- The phase in the proof world, where operator `i` starts on its keys `keys i` or aborts with no
keys, is the phase of the frame from the start cut of these keys, for an adversary with any
start. -/
theorem closedPhase_eq_startCutOf (R : Run C P) (keys : C.Party → Option (Tsig.Keys C)) (S : Type)
    (st st' : OracleComp (unifSpec + StreamWorld hs C) S)
    (r : S → (C.Party → C.Party → Option (Msg E)) →
      OracleComp (unifSpec + StreamWorld hs C) (S × (C.Party → C.Party → Option (Msg E))))
    (fuel : ℕ) (x : ExecM (StreamWorld hs C) C E P Unit) (state : S) (w : World hs C) :
    (simulateQ worldImpl (executePhase publicRoles R.D ⟨S, st, r⟩ fuel state fun i =>
        match keys i with
        | some k => x.runFrom (ExecState.start (contextOf i k) R.pub R.session)
        | none => failure)).run w =
      phase worldRoles R.D ⟨S, st', r⟩ fuel x (R.startCutOf keys state w) := by
  rw [ThresholdLeanXmss.Dkg.simulateQ_executePhase, publicRoles_through]
  unfold phase
  rw [executePhase_start worldRoles R.D S st st' r]
  congr 1
  apply executePhase_congr_honest
  intro i hi
  rcases h : keys i with _ | k <;> simp [Run.startCutOf, hi, h]

end Phase

end ThresholdLeanXmss.Mpc
