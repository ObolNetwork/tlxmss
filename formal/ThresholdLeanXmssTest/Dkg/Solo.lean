module

public import ThresholdLeanXmssTest.Dkg.Paths

/-!
# The transcript with one honest operator

Local oracle replies are unrestricted.
-/

@[expose] public section

set_option autoImplicit false

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing.QueryCount

open ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open OracleComp OracleSpec
open PFunctor.FreeM (Path output)

abbrev single : Committee := ⟨1, by decide⟩
abbrev onlyOperator : single.Party := ⟨0, by decide⟩

theorem only_eq (i : single.Party) : i = onlyOperator := Fin.ext (by have h : i.val < 1 := i.isLt; change i.val = 0; omega)

variable {ι α β E : Type} {hs : OracleSpec ι} {c : (unifSpec + hs).Domain → ℕ}
abbrev SoloQueries.Ps (hs : OracleSpec ι) (E : Type) := PartySpec hs single E RealSpec

open SoloQueries (Ps)

/-- The two counters of the singleton execution, forwarded hashes and synchronous rounds. -/
def soloPaths (c : (unifSpec + hs).Domain → ℕ) :
    OracleComp (Ps hs E) α → (α → ℕ → ℕ → Prop) → Prop
  | .pure a, post => post a 0 0
  | .liftBind (.inl (.inl t)) f, post => ∀ u, soloPaths c (f u) fun a n r => post a (c t + n) r
  | .liftBind (.inl (.inr out)) f, post => soloPaths c (f (fun _ => out onlyOperator))
      fun a n r => post a n (1 + r)
  | .liftBind (.inr t) _, _ => t.elim

variable {x : OracleComp (Ps hs E) α} {P Q : α → ℕ → ℕ → Prop}

/-- Consequence for the postcondition on a singleton path. -/
theorem soloPaths_weaken (h : soloPaths c x P) (hh : ∀ a n r, P a n r → Q a n r) : soloPaths c x Q := by
  induction x using OracleComp.inductionOn generalizing P Q with
  | pure a => exact hh _ _ _ h
  | query_bind t k ih =>
    rcases t with (q | box) | t
    · exact fun u => ih u (h u) fun a n r => hh a (c q + n) r
    · exact ih _ h fun a n r => hh a n (1 + r)
    · exact t.elim

/-- Sequential local work adds the two counters separately. -/
theorem soloPaths_bind {f : α → OracleComp (Ps hs E) β} {R : β → ℕ → ℕ → Prop}
    (h : soloPaths c x P)
    (hf : ∀ a n r, P a n r → soloPaths c (f a) (fun b m s => R b (n + m) (r + s))) :
    soloPaths c (x >>= f) R := by
  induction x using OracleComp.inductionOn generalizing P R with
  | pure a => simpa only [pure_bind, Nat.zero_add] using hf a 0 0 h
  | query_bind t k ih =>
    rw [bind_assoc]
    rcases t with (q | box) | t
    · intro u
      refine ih u (h u) ?_
      intro a n r hp
      simpa only [Nat.add_assoc] using hf a (c q + n) r hp
    · refine ih _ h ?_
      intro a n r hp
      simpa only [Nat.add_assoc] using hf a n (1 + r) hp
    · exact t.elim

/-- A successful singleton run with its output postcondition and its two exact counts. -/
def Solo (c : (unifSpec + hs).Domain → ℕ) (x : PartyM hs single E RealSpec α)
    (n r : ℕ) (P : α → Prop) : Prop :=
  soloPaths c x.run fun o k t => ∃ a, o = some a ∧ k = n ∧ t = r ∧ P a

variable {y : PartyM hs single E RealSpec α} {n r m s : ℕ} {U : α → Prop} {V : β → Prop}

/-- A pure instruction succeeds immediately. -/
theorem solo_pure (a : α) (h : U a) : Solo c (pure a : PartyM hs single E RealSpec α) 0 0 U :=
  ⟨a,rfl,rfl,rfl,h⟩

/-- A successful prefix continues with the returned value. -/
theorem Solo.bind {f : α → PartyM hs single E RealSpec β} (h : Solo c y n r U)
    (hf : ∀ a, U a → Solo c (f a) m s V) : Solo c (y >>= f) (n + m) (r + s) V := by
  unfold Solo at *
  simp only [OptionT.run_bind, Option.elimM]
  refine soloPaths_bind h ?_
  rintro _ _ _ ⟨a,rfl,rfl,rfl,ha⟩
  refine soloPaths_weaken (hf a ha) ?_
  rintro _ _ _ ⟨b,rfl,rfl,rfl,hb⟩
  exact ⟨b,rfl,rfl,rfl,hb⟩

/-- Weakening only the output property preserves both counts. -/
theorem Solo.weaken (h : Solo c y n r U) {V : α → Prop} (hv : ∀ a, U a → V a) :
    Solo c y n r V := by
  refine soloPaths_weaken h ?_
  rintro _ _ _ ⟨a,rfl,rfl,rfl,ha⟩
  exact ⟨a,rfl,rfl,rfl,hv a ha⟩

/-- A local oracle computation keeps its path charge and takes no rounds. -/
theorem solo_local (oa : OracleComp (unifSpec + hs) α) (h : ExactCalls c oa n)
    (post : ∀ a ∈ support oa, U a) : Solo c (localStep (E := E) (C := single) oa) n 0 U := by
  have hl (oa : OracleComp (unifSpec + hs) α) :
      soloPaths c (liftComp oa (Ps hs E)) (fun a k t =>
        ∃ path : Path oa, output oa path = a ∧ PFunctor.FreeM.Path.charge c oa path = k ∧ t = 0) := by
    induction oa using OracleComp.inductionOn with
    | pure a => exact ⟨PUnit.unit, rfl, rfl, rfl⟩
    | query_bind q k ih =>
      rw [liftComp_bind, liftComp_liftM_query, liftM_query_party]
      intro u
      refine soloPaths_weaken (ih u) ?_
      rintro a n t ⟨p,ha,hk,ht⟩
      exact ⟨⟨u,p⟩, ha, congrArg (c q + ·) hk, ht⟩
  unfold Solo localStep
  change soloPaths c ((liftComp oa (Ps hs E)) >>= (pure ∘ some)) _
  refine soloPaths_bind (hl oa) ?_
  rintro _ _ _ ⟨path,rfl,rfl,rfl⟩
  exact ⟨_,rfl, (Nat.add_zero _).trans (h path),rfl,post _ (Tracks.output_mem oa path)⟩

/-- An exchange with no self-abort takes one round and returns the self-message. -/
theorem solo_exchange (out : Mail single E) (h : Msg.isAbort (out onlyOperator) = false) :
    Solo c (exchange (hs := hs) (G := RealSpec) out) 0 1 (fun ib => ib = fun _ => out onlyOperator) := by
  have no : (single.parties.any fun _ => Msg.isAbort (out onlyOperator)) = false := by simp [h]
  unfold Solo exchange
  simp only [OptionT.run_bind, OptionT.run_lift, Option.elimM, bind_assoc, pure_bind]
  change soloPaths c ((if (single.parties.any fun _ => Msg.isAbort (out onlyOperator)) then failure else
    (pure (fun _ : single.Party => out onlyOperator) : PartyM hs single E RealSpec _)).run) _
  rw [no]
  exact ⟨_,rfl,rfl,rfl,rfl⟩

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing.QueryCount
