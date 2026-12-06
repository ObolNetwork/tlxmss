module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Rerand

/-!
# Messages of a check round

A coin round opens the converted PRSS shares. A reshare round sends the value of each filled term
to its other holders and updates their views.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}

section Rounds

variable (hash : Hash C (OracleComp (unifSpec + hs))) [Field E] [Algebra Bit E]
  (K : Constants C E) (ctx : Context C)

/-- A check round draws at its label from the stream of each held term and each pair. -/
def checkDraws (idx count ρ : ℕ) : OracleComp (unifSpec + hs) (PrssOutput C E) := do
  let r ← C.terms.mapM fun T =>
    if ctx.self ∈ C.holders T then
      (elementCodec hash K).draw (.term T) (ctx.prss.term T) ρ idx count
    else pure fun _ => 0
  let Z ← C.parties.mapM fun j =>
    if h : j = ctx.self then pure fun _ => 0
    else (elementCodec hash K).draw (.pair (C.pairOf ctx.self j (Ne.symm h))) (ctx.prss.pair j)
      ρ idx count
  pure (fun T => r.getD (C.terms.idxOf T) fun _ => 0, fun j => Z.getD j.val fun _ => 0)

/-- An operator sends the first `count` entries to each other operator in `OpenSh`. -/
def openShOut (v : ℕ → E) (count : ℕ) : Mail C E :=
  fun j => if j = ctx.self then none else some (.elements (vector count v))

/-- The share of operator `j` at `OpenSh`, from the inbox. -/
def openShShare (v : ℕ → E) (inbox : Mail C E) : C.Party → ℕ → E :=
  fun j g => if j = ctx.self then v g else Msg.elementAt (inbox j) g

/-- **Opening test.** Each share must lie on the polynomial through the first `t` shares. -/
def openShOk (v : ℕ → E) (count : ℕ) (inbox : Mail C E) : Prop :=
  ∀ j : C.Party, ∀ g < count, openShShare ctx v inbox j g =
    ∑ l ∈ Finset.univ.filter (fun l : C.Party => l.val < C.t),
      lagrangeFirst K (K.point j) l * openShShare ctx v inbox l g

/-- The opened value of `OpenSh`. -/
def openShValue (v : ℕ → E) (inbox : Mail C E) : ℕ → E := fun g =>
  ∑ l ∈ Finset.univ.filter (fun l : C.Party => l.val < C.t),
    lagrangeFirst K 0 l * openShShare ctx v inbox l g

omit [Field E] [Algebra Bit E] in
/-- The image of a test, as a program that ends with one local result. -/
theorem map_require {α : Type} (c : Prop) (f : Unit → α) :
    (f <$> require c : PartyM hs C E RealSpec α) =
      OptionT.mk (pure (if c then some (f ()) else none)) := by
  by_cases h : c <;> simp [require, h] <;> rfl

omit [Field E] [Algebra Bit E] in
/-- A test and then a value, as a program that ends with one local result. -/
theorem require_bind_pure {α : Type} (c : Prop) (x : α) :
    (require c >>= fun _ => pure x : PartyM hs C E RealSpec α) =
      OptionT.mk (liftComp (pure (if c then some x else none) :
        OracleComp (unifSpec + hs) (Option α)) (PartySpec hs C E RealSpec)) := by
  by_cases h : c <;> simp [require, h] <;> rfl

/-- A coin of the check at one operator is a program of one round. -/
theorem coin_run (count : ℕ) (st : RunState C) :
    ((realCheckBuildingBlocks hash K ctx).coin count).run st =
      oneRound (checkDraws hash K ctx 1 count st.label)
        (fun rz => openShOut ctx (conv K ctx rz.1) count)
        (fun rz inbox => pure (if openShOk K ctx (conv K ctx rz.1) count inbox then
          some (vector count (openShValue K ctx (conv K ctx rz.1) inbox),
            ({ st with label := st.label + 1 } : RunState C))
          else none)) := by
  unfold oneRound checkDraws
  simp only [localStep_bind, localStep_pure, bind_assoc, pure_bind]
  simp [realCheckBuildingBlocks, prssRandomness, freshLabel, coinWith, openSh]
  refine bind_congr fun r => bind_congr fun Z => bind_congr fun inbox => ?_
  rw [map_require]
  unfold openShOk openShValue openShShare
  simp only [mul_ite]
  congr

/-- The products of an `extendMult` at one operator. -/
def productValues (products : List (Product C E)) : ℕ → E := fun g =>
  match products[g]? with | some p => productShare K ctx p | none => 0

/-- The value `u_i` that operator `i` sends in a reshare of elements of the check. -/
def reshareU (v : ℕ → E) (rz : PrssOutput C E) : ℕ → E := fun g =>
  v g + ∑ j ∈ Finset.univ.erase ctx.self, rz.2 j g +
    ∑ T ∈ Finset.univ.filter (fun T => T ∉ filledTerms K ∧ K.owner T = ctx.self), rz.1 T g

/-- An operator sends its reshare value to the other holders of the term it fills. -/
def reshareOut (v : ℕ → E) (count : ℕ) (rz : PrssOutput C E) : Mail C E := fun j =>
  if j ≠ ctx.self ∧ j ∈ C.holders (K.filled ctx.self) then
    some ((elementCodec hash K).pack (vector count (reshareU K ctx v rz)))
  else none

/-- The new sharing of a reshare of elements at one operator. -/
def reshareZ (v : ℕ → E) (count : ℕ) (rz : PrssOutput C E) (inbox : Mail C E) : Shares C E :=
  fun T g =>
    if ctx.self ∉ C.holders T ∨ count ≤ g then 0
    else if T ∈ filledTerms K then
      ∑ j ∈ Finset.univ.filter (K.filled · = T),
        if j = ctx.self then reshareU K ctx v rz g else (elementCodec hash K).unpack (inbox j) g
    else rz.1 T g

/-- After the reshare, each held view includes the filled values. -/
def reshareRun (count : ℕ) (z : Shares C E) (st : RunState C) : RunState C :=
  ⟨fun T => if ctx.self ∈ C.holders T then
      st.history T ++ ((List.range count).filter fun g => (filler K .peer T g).isSome).flatMap
        ((elementCodec hash K).toBits ∘ z T)
    else st.history T, st.label + 1, st.tag⟩

/-- An `extendMult` of the check at one operator is a program of one round. -/
theorem extendMult_run (products : List (Product C E)) (st : RunState C) :
    ((realCheckBuildingBlocks hash K ctx).extendMult products).run st =
      oneRound (checkDraws hash K ctx 0 products.length st.label)
        (reshareOut hash K ctx (productValues K ctx products) products.length)
        (fun rz inbox => pure (some
          (reshareZ hash K ctx (productValues K ctx products) products.length rz inbox,
            reshareRun hash K ctx products.length
              (reshareZ hash K ctx (productValues K ctx products) products.length rz inbox)
              st))) := by
  unfold oneRound checkDraws reshareOut reshareZ reshareRun reshareU productValues
  simp only [localStep_bind, localStep_pure, bind_assoc, pure_bind]
  simp [realCheckBuildingBlocks, prssRandomness, freshLabel, reshare, record,
    optionT_mk_pure_some]
  rfl

/-- The outbox of a reshare of elements with the messages `extra` in its frame. -/
def reshareExtraOut (v : ℕ → E) (count : ℕ) (extra : Mail C E) (rz : PrssOutput C E) :
    Mail C E := fun j =>
  (extra j).map fun m => .bundle (m :: (reshareOut hash K ctx v count rz j).toList)

/-- The reshare and view comparison use separate components of the same frame, so they take a
single round. -/
theorem compareMult_run {d : ℕ} (r : Fin d → E) (products : List (Product C E)) (st : RunState C) :
    (compareMult hash K ctx r products).run st =
      oneRound (checkDraws hash K ctx 0 products.length st.label)
        (reshareExtraOut hash K ctx (productValues K ctx products) products.length
          (compareOut ctx r st.history))
        (fun rz inbox => pure (if compareOk ctx r st.history fun j => Msg.part (inbox j) 0 then
          some (reshareZ hash K ctx (productValues K ctx products) products.length rz
              (fun j => Msg.part (inbox j) 1),
            reshareRun hash K ctx products.length
              (reshareZ hash K ctx (productValues K ctx products) products.length rz
                fun j => Msg.part (inbox j) 1)
              st)
          else none)) := by
  unfold oneRound checkDraws reshareExtraOut reshareOut reshareZ reshareRun reshareU productValues
  simp only [localStep_bind, localStep_pure, bind_assoc, pure_bind]
  simp [compareMult, prssRandomness, freshLabel, reshareExtra, record]
  refine bind_congr fun rr => bind_congr fun ZZ => ?_
  congr 1
  · congr 1
    funext j
    cases compareOut ctx r st.history j with
    | none => rfl
    | some m =>
      simp only [Option.map_some]
      split_ifs <;> rfl
  · funext inbox
    rw [map_require]
    rfl

/-- The masks of the check at one operator are local draws at one round label. -/
theorem randElements_run (count : ℕ) (st : RunState C) :
    ((realCheckBuildingBlocks (G := RealSpec) hash K ctx).randElements count).run st =
      (fun rz => (rz, ({ st with label := st.label + 1 } : RunState C))) <$>
        localStep (checkDraws hash K ctx 1 count st.label) := by
  unfold checkDraws
  simp [realCheckBuildingBlocks, prssRandomness, freshLabel, localStep_bind]
  simp only [map_eq_bind_pure_comp, localStep_bind, localStep_pure, bind_assoc, Function.comp_def,
    pure_bind]

/-- `OpenSh` at one operator is a program of one round with no local step before it. -/
theorem openSh_eq (v : ℕ → E) (count : ℕ) :
    openSh (hs := hs) (G := RealSpec) K ctx v count =
      oneRound (pure ()) (fun _ => openShOut ctx v count)
        (fun _ inbox => pure (if openShOk K ctx v count inbox then
          some (openShValue K ctx v inbox) else none)) := by
  unfold oneRound openSh
  simp only [localStep_pure, pure_bind]
  refine bind_congr fun inbox => ?_
  rw [require_bind_pure]
  unfold openShOk openShValue openShShare
  congr

end Rounds

/-- A passed comparison at operator `i` with the honest message of operator `j` gives equal values
of the views of each term that both hold. -/
theorem viewValue_eq_of_compareOk [Field E] [Algebra Bit E] {ctxI ctxJ : Context C} {d : ℕ}
    (r : Fin d → E) (hI hJ : C.Term → List Bit) (inbox : Mail C E) (ne : ctxJ.self ≠ ctxI.self)
    (msg : inbox ctxJ.self = compareOut ctxJ r hJ ctxI.self)
    (ok : compareOk ctxI r hI inbox) (T : C.Term) (memI : ctxI.self ∈ C.holders T)
    (memJ : ctxJ.self ∈ C.holders T) : viewValue r (hJ T) = viewValue r (hI T) := by
  have h := ok T memI ctxJ.self memJ ne
  rw [msg] at h
  unfold compareOut at h
  simp only [Ne.symm ne, ↓reduceIte] at h
  simp only [Msg.elementAt] at h
  have list : (C.terms.filter fun T' => ctxJ.self ∈ C.holders T' ∧ ctxI.self ∈ C.holders T') =
      C.terms.filter fun T' => ctxI.self ∈ C.holders T' ∧ ctxJ.self ∈ C.holders T' := by
    congr 1
    funext T'
    exact decide_eq_decide.2 and_comm
  rw [list] at h
  have mem : T ∈ C.terms.filter fun T' => ctxI.self ∈ C.holders T' ∧ ctxJ.self ∈ C.holders T' :=
    List.mem_filter.2 ⟨by simp [Committee.terms], by simp [memI, memJ]⟩
  rw [← h, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem mem)]
  simp [List.getElem_idxOf]

end ThresholdLeanXmss.Mpc
