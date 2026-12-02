module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.ProgramFacts
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.MapMonad

/-!
# A coupling of a run with a log and a run without it

`Couple Inv Q proj x y` says that `x`, a computation with a state, is the computation `y` with one
more state. The rules are the rules of a relational program logic for `pure`, `bind`, a lift and
`ofFnInOrder`. The real identity uses them for the log of the threshold-PRF experiment against the
signing game.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.RealIdentity

open OracleComp OracleSpec
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)

/-- The computations of the games, with coins and the hash. -/
abbrev Rom := OracleComp (unifSpec + HashSpec)

/-- `x` from a state with `Inv` is `y` with one more state, and its end state has `Q`. One
computation gives the two results, and `y` sees the result of `x` only through `proj`. -/
def Couple {L α β : Type} (Inv : L → Prop) (Q : α × L → Prop) (proj : α → β)
    (x : StateT L Rom α) (y : Rom β) : Prop :=
  ∀ l, Inv l → ∃ c : Rom {p : α × L // Q p}, x.run l = Subtype.val <$> c ∧ y = (fun p => proj p.1.1) <$> c

variable {L α β γ δ : Type}

theorem Couple.eq {Inv : L → Prop} {Q : α × L → Prop} {proj : α → β} {x : StateT L Rom α} {y : Rom β}
    (h : Couple Inv Q proj x y) (l : L) (hl : Inv l) : y = (fun p => proj p.1) <$> x.run l := by
  obtain ⟨c, hx, hy⟩ := h l hl
  rw [hx, hy, Functor.map_map]

theorem Couple.mono {Inv Inv' : L → Prop} {Q Q' : α × L → Prop} {proj : α → β} {x : StateT L Rom α}
    {y : Rom β} (h : Couple Inv Q proj x y) (hInv : ∀ l, Inv' l → Inv l) (hQ : ∀ p, Q p → Q' p) :
    Couple Inv' Q' proj x y := by
  intro l hl
  obtain ⟨c, hx, hy⟩ := h l (hInv l hl)
  refine ⟨(fun p => ⟨p.1, hQ p.1 p.2⟩) <$> c, ?_, ?_⟩
  · rw [hx, Functor.map_map]
  · rw [hy, Functor.map_map]

theorem couple_pure {Inv : L → Prop} {Q : α × L → Prop} (proj : α → β) (a : α)
    (h : ∀ l, Inv l → Q (a, l)) : Couple Inv Q proj (pure a) (pure (proj a)) :=
  fun l hl => ⟨pure ⟨(a, l), h l hl⟩, by simp, by simp⟩

theorem couple_bind {Inv : L → Prop} {Q₁ : α × L → Prop} {Q₂ : γ × L → Prop} {proj₁ : α → β}
    {proj₂ : γ → δ} {x : StateT L Rom α} {y : Rom β} {f : α → StateT L Rom γ} {g : β → Rom δ}
    (h₁ : Couple Inv Q₁ proj₁ x y) (h₂ : ∀ a, Couple (fun l => Q₁ (a, l)) Q₂ proj₂ (f a) (g (proj₁ a))) :
    Couple Inv Q₂ proj₂ (x >>= f) (y >>= g) := by
  intro l hl
  obtain ⟨c, hx, hy⟩ := h₁ l hl
  choose cf hcf using fun p : {p : α × L // Q₁ p} => h₂ p.1.1 p.1.2 p.2
  refine ⟨c >>= cf, ?_, ?_⟩
  · simp only [StateT.run_bind, hx, bind_map_left, map_bind]
    exact bind_congr fun p => (hcf p).1
  · simp only [hy, bind_map_left, map_bind]
    exact bind_congr fun p => (hcf p).2

theorem couple_map {Inv : L → Prop} {Q₁ : α × L → Prop} {Q₂ : γ × L → Prop} {proj₁ : α → β}
    {proj₂ : γ → δ} {x : StateT L Rom α} {y : Rom β} (f : α → γ) (g : β → δ)
    (h : Couple Inv Q₁ proj₁ x y) (hQ : ∀ a l, Q₁ (a, l) → Q₂ (f a, l)) (hproj : ∀ a, proj₂ (f a) = g (proj₁ a)) :
    Couple Inv Q₂ proj₂ (f <$> x) (g <$> y) := by
  rw [← bind_pure_comp, ← bind_pure_comp]
  refine couple_bind h fun a => ?_
  rw [← hproj]
  exact couple_pure _ _ fun l hl => hQ a l hl

/-- A computation with no state, lifted, keeps each property of the state. -/
theorem couple_lift (Inv : L → Prop) (y : Rom α) :
    Couple Inv (fun p => Inv p.2) id (liftM y : StateT L Rom α) y := by
  intro l hl
  refine ⟨(fun a => ⟨(a, l), hl⟩) <$> y, ?_, ?_⟩
  · simp [StateT.run_monadLift, Functor.map_map]
  · simp [Functor.map_map]

/-- `ofFnInOrder` from the inside of the builder. -/
theorem couple_ofFnInOrder_go (Inv : L → Prop) {n : ℕ} (f : Fin n → StateT L Rom α) (g : Fin n → Rom α)
    (h : ∀ i, Couple Inv (fun p => Inv p.2) id (f i) (g i)) :
    ∀ (r : ℕ) (acc : Array α) (hr : acc.size + r = n),
      Couple Inv (fun p => Inv p.2) id (HashSig.ofFnInOrder.go n f r acc hr) (HashSig.ofFnInOrder.go n g r acc hr)
  | 0, acc, hr => couple_pure id _ fun _ hl => hl
  | r + 1, acc, hr => by
    rw [HashSig.ofFnInOrder.go, HashSig.ofFnInOrder.go]
    exact couple_bind (h _) fun a => couple_ofFnInOrder_go Inv f g h r _ _

theorem couple_ofFnInOrder (Inv : L → Prop) {n : ℕ} (f : Fin n → StateT L Rom α) (g : Fin n → Rom α)
    (h : ∀ i, Couple Inv (fun p => Inv p.2) id (f i) (g i)) :
    Couple Inv (fun p => Inv p.2) id (HashSig.ofFnInOrder n f) (HashSig.ofFnInOrder n g) :=
  couple_ofFnInOrder_go Inv f g h n _ _

end ThresholdLeanXmss.Reduction.RealIdentity
