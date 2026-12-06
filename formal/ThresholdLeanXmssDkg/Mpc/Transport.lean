module

public import VCVio.OracleComp.ProbComp

/-!
# Transport of events between two runs

An event of one run implies a related event of the other run, except for a fixed mass.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open OracleComp OracleSpec ENNReal

/-- Each event of `x` goes to each event of `y` that `R` relates to it, except for the mass `ε`.
An `ε`-coupling with the relation `R` gives it. -/
def Transports {α β : Type} (ε : ℝ≥0∞) (R : α → β → Prop) (x : ProbComp α) (y : ProbComp β) :
    Prop :=
  ∀ (p : α → Prop) (q : β → Prop), (∀ a b, R a b → p a → q b) →
    Pr{let a ← x}[p a] ≤ Pr{let b ← y}[q b] + ε

/-- The sequence rule of `Transports`. -/
def TransportsBind : Prop :=
  ∀ {α β γ δ : Type} (ε ε' : ℝ≥0∞) (R : α → β → Prop) (S : γ → δ → Prop) (x : ProbComp α)
    (y : ProbComp β) (f : α → ProbComp γ) (g : β → ProbComp δ),
    Transports ε R x y → (∀ a b, R a b → Transports ε' S (f a) (g b)) →
      Transports (ε + ε') S (x >>= f) (y >>= g)

end ThresholdLeanXmss.Mpc
