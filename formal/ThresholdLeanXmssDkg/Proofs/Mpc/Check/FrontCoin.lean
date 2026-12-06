module

public import ThresholdLeanXmssDkg.Proofs.Mpc.HeadLaw

/-!
# Honest execution of the front of the tail

The operators draw masks and reshare in the same round. They open the last coin in the next round.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

section Forms

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E P : Type} [Field E] [Algebra Bit E]
  (hash : Hash C (OracleComp (unifSpec + StreamWorld hs C))) (K : Constants C E) (N : ℕ)

/-- The two products of the last reshare, from the masks `w` and the head entry `x`. -/
def frontProducts (x : HeadEntry C P E) (w : Shares C E) : List (Product C E) :=
  [.shamir (fun _ => conv K x.1.ctx w 0) (fun _ => conv K x.1.ctx w 1) 1,
    .shamir (fun _ => conv K x.1.ctx w 0 + x.2.1.1 0) (fun _ => conv K x.1.ctx w 1 + x.2.1.2.1 0) 1]

/-- Draw the masks in the round that reshares the final products. -/
def frontReshareAt (x : HeadEntry C P E) :
    PartyM (StreamWorld hs C) C E RealSpec (HeadEntry C P E × (Shares C E × Shares C E) × RunState C) :=
  (fun y => (x, y)) <$> (do
    let w ← (realCheckBuildingBlocks hash K x.1.ctx).randElements 2
    let q ← (realCheckBuildingBlocks hash K x.1.ctx).extendMult (frontProducts K x w.1)
    pure (w.1, q)).run x.2.2

/-- Open the final coin in the round after the reshare. -/
def frontCoinAt (_N : ℕ) (y : HeadEntry C P E × (Shares C E × Shares C E) × RunState C) :
    PartyM (StreamWorld hs C) C E RealSpec (FrontEntry C P E) :=
  (fun r => (y.1, ((conv K y.1.1.ctx y.2.1.1 0, conv K y.1.1.ctx y.2.1.1 1,
      conv K y.1.1.ctx y.2.1.2 0, conv K y.1.1.ctx y.2.1.2 1), r.1), r.2)) <$>
    ((realCheckBuildingBlocks hash K y.1.1.ctx).coin 1).run y.2.2

/-- The front at one entry is its reshare and then its coin. -/
private theorem frontAt_eq (x : HeadEntry C P E) :
    ((fun y => (x, y)) <$> (tailFront K x.1.ctx (realCheckBuildingBlocks hash K x.1.ctx) N x.2.1.1
      x.2.1.2.1).run x.2.2 : PartyM (StreamWorld hs C) C E RealSpec (FrontEntry C P E)) =
      frontReshareAt hash K x >>= frontCoinAt hash K N := by
  rw [show frontCoinAt hash K N = fun y => frontCoinAt hash K N y from rfl]
  simp only [frontReshareAt, frontCoinAt, frontProducts, tailFront, StateT.run_bind, map_bind,
    bind_map_left, bind_pure_comp, StateT.run_map, Functor.map_map, bind_assoc]

omit [Field E] [Algebra Bit E] in
/-- A local step and then a program of one round is a program of one round. -/
private theorem localStep_bind_oneRound {ρ₁ ρ₂ α : Type} (l₀ : OracleComp (unifSpec + StreamWorld hs C) ρ₁)
    (l : ρ₁ → OracleComp (unifSpec + StreamWorld hs C) ρ₂) (out : ρ₁ → ρ₂ → Mail C E)
    (post : ρ₁ → ρ₂ → Mail C E → OracleComp (unifSpec + StreamWorld hs C) (Option α)) :
    (localStep l₀ >>= fun a => oneRound (l a) (out a) (post a) :
      PartyM (StreamWorld hs C) C E RealSpec α) =
      oneRound (l₀ >>= fun a => (fun r => (a, r)) <$> l a) (fun p => out p.1 p.2)
        (fun p inbox => post p.1 p.2 inbox) := by
  unfold oneRound
  simp only [localStep_bind, bind_assoc, map_eq_bind_pure_comp, Function.comp_def, localStep_pure,
    pure_bind]

/-- The masks and the last reshare of the front are a program of one round. -/
theorem frontReshareAt_eq (x : HeadEntry C P E) :
    frontReshareAt hash K x =
      oneRound (checkDraws hash K x.1.ctx 1 2 x.2.2.label >>= fun w =>
          (fun r => (w, r)) <$> checkDraws hash K x.1.ctx 0 2 (x.2.2.label + 1))
        (fun p => reshareOut hash K x.1.ctx (productValues K x.1.ctx (frontProducts K x p.1.1)) 2 p.2)
        (fun p inbox => pure (some (x, (p.1.1,
          reshareZ hash K x.1.ctx (productValues K x.1.ctx (frontProducts K x p.1.1)) 2 p.2 inbox),
          reshareRun hash K x.1.ctx 2
            (reshareZ hash K x.1.ctx (productValues K x.1.ctx (frontProducts K x p.1.1)) 2 p.2 inbox)
            ({ x.2.2 with label := x.2.2.label + 1 } : RunState C)))) := by
  refine Eq.trans ?_ (localStep_bind_oneRound (checkDraws hash K x.1.ctx 1 2 x.2.2.label)
    (fun _ => checkDraws hash K x.1.ctx 0 2 (x.2.2.label + 1))
    (fun w r => reshareOut hash K x.1.ctx (productValues K x.1.ctx (frontProducts K x w.1)) 2 r)
    (fun w r inbox => pure (some (x, (w.1,
      reshareZ hash K x.1.ctx (productValues K x.1.ctx (frontProducts K x w.1)) 2 r inbox),
      reshareRun hash K x.1.ctx 2
        (reshareZ hash K x.1.ctx (productValues K x.1.ctx (frontProducts K x w.1)) 2 r inbox)
        ({ x.2.2 with label := x.2.2.label + 1 } : RunState C)))))
  unfold frontReshareAt
  simp only [StateT.run_bind, randElements_run, bind_map_left, map_bind, StateT.run_pure]
  refine bind_congr fun w => ?_
  rw [extendMult_run]
  simp only [map_pure, bind_pure_comp]
  rw [map_oneRound]
  simp only [map_pure, Option.map_some]
  rfl

/-- The last coin of the front is a program of one round. -/
theorem frontCoinAt_eq (y : HeadEntry C P E × (Shares C E × Shares C E) × RunState C) :
    frontCoinAt hash K N y =
      oneRound (checkDraws hash K y.1.1.ctx 1 1 y.2.2.label)
        (fun rz => openShOut y.1.1.ctx (conv K y.1.1.ctx rz.1) 1)
        (fun rz inbox => pure (if openShOk K y.1.1.ctx (conv K y.1.1.ctx rz.1)
            1 inbox then
          (fun τ => some (y.1, ((conv K y.1.1.ctx y.2.1.1 0, conv K y.1.1.ctx y.2.1.1 1,
            conv K y.1.1.ctx y.2.1.2 0, conv K y.1.1.ctx y.2.1.2 1), τ),
            ({ y.2.2 with label := y.2.2.label + 1 } : RunState C)))
            (vector 1
              (openShValue K y.1.1.ctx (conv K y.1.1.ctx rz.1) inbox))
          else none)) := by
  unfold frontCoinAt
  rw [coin_run, map_oneRound]
  congr 1
  funext rz inbox
  by_cases ok : openShOk K y.1.1.ctx (conv K y.1.1.ctx rz.1) 1 inbox <;>
    simp [ok]

/-- The phase of the front is the phase of its reshare and then the phase of its coin. -/
theorem frontPhase_eq [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] (D : Coalition C)
    (net : NetAdversary (StreamWorld hs C) C E)
    (h : HeadCut C P E (World hs C) net.State) :
    frontPhase hash K D net N h =ᵈ
      (cutPhase D net 1 (frontReshareAt hash K) h >>= cutPhase D net 1 (frontCoinAt hash K N)) := by
  have e : frontPhase hash K D net N h =
      cutPhase D net (1 + 1) (fun x => frontReshareAt hash K x >>= frontCoinAt hash K N) h := by
    unfold frontPhase cutPhase
    simp only [frontAt_eq]
  rw [e]
  exact cutPhase_bind D net 1 1 _ _ (fun x => by rw [frontReshareAt_eq]; exact timed_oneRound _ _ _) h

/-- The last reshare draws the masks before it draws the reshare randomness. -/
def frontLoc (x : HeadEntry C P E) :
    OracleComp (unifSpec + StreamWorld hs C) (PrssOutput C E × PrssOutput C E) :=
  checkDraws hash K x.1.ctx 1 2 x.2.2.label >>= fun w =>
    (fun r => (w, r)) <$> checkDraws hash K x.1.ctx 0 2 (x.2.2.label + 1)

/-- The values of the last reshare at `x` with the masks `w`. -/
def frontValues (x : HeadEntry C P E) (w : Shares C E) : ℕ → E :=
  productValues K x.1.ctx (frontProducts K x w)

/-- The messages of the last reshare. -/
def frontOut (x : HeadEntry C P E) (p : PrssOutput C E × PrssOutput C E) : Mail C E :=
  reshareOut hash K x.1.ctx (frontValues K x p.1.1) 2 p.2

/-- The last step of the last reshare. -/
def frontPost (x : HeadEntry C P E) (p : PrssOutput C E × PrssOutput C E) (inbox : Mail C E) :
    OracleComp (unifSpec + StreamWorld hs C)
      (Option (HeadEntry C P E × (Shares C E × Shares C E) × RunState C)) :=
  pure (some (x, (p.1.1, reshareZ hash K x.1.ctx (frontValues K x p.1.1) 2 p.2 inbox),
    reshareRun hash K x.1.ctx 2 (reshareZ hash K x.1.ctx (frontValues K x p.1.1) 2 p.2 inbox)
      ({ x.2.2 with label := x.2.2.label + 1 } : RunState C)))

end Forms

section Facts

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
  {C : Committee} {E : Type} [Field E] [Algebra Bit E] (real : Hash C (OracleComp (unifSpec + hs)))
  (K : Constants C E) {P : Type}

/-- After a live head, each cut after the front has the cells of the last challenge cached, the
challenge of each live operator is the sum of their values, and all operators have the same coin. -/
private theorem frontCoin_facts [CharP E 2] (R : Run C P) (empty : R.D = noCoalition) (pre : Program P)
    (N : ℕ) (h : HeadCut C P E (World hs C) (liftNet (honestNet : NetAdversary hs C E)).State)
    (hl : HalvingLive real K R pre N (halvings N - sliceBits) h)
    (f : FrontCut C P E (World hs C) (liftNet (honestNet : NetAdversary hs C E)).State)
    (hf : f ∈ support (frontPhase (hiddenHash real R.D) K R.D (liftNet honestNet) N h)) :
    (∀ T j, (f.2.2 (coinCell R.dealing.seed (frontLabel R pre N) T 0 j)).isSome) ∧
    (∀ i z, f.1.2 i = some z → backChallenge z =
      coinValue K R.dealing.seed (frontLabel R pre N) (fun x => (f.2.2 x).getD 0) 0) ∧
    ∀ i j zi zj, f.1.2 i = some zi → f.1.2 j = some zj → zi.2.1.2 = zj.2.1.2 := by
  obtain ⟨c, e, -, -, -, ent, hh, -, cl⟩ := hl
  obtain ⟨self, keys, -, label, -⟩ := cl
  have honest : ∀ i : C.Party, i ∉ (noCoalition (C := C)).1 := fun i => by simp [noCoalition]
  rw [empty] at hf
  rw [support_eq_of_evalDistEq (frontPhase_eq (hiddenHash real noCoalition) K N noCoalition
    (liftNet honestNet) h)] at hf
  simp only [support_bind, Set.mem_iUnion] at hf
  obtain ⟨x, hx, hf⟩ := hf
  obtain ⟨-, rs, sent, -, locs, each⟩ := cutPhase_oneRound_facts noCoalition _ _ _ honest
    (liftNet honestNet) 0 _ (fun x => frontReshareAt_eq (hiddenHash real noCoalition) K x) h x hx
  have xent : ∀ j, ∃ y, x.1.2 j = some y ∧ y.1 = ent j ∧ y.2.2.label = (ent j).2.2.label + 2 := by
    intro j
    obtain ⟨r, hr, -⟩ := locs j (ent j) (hh j)
    have reached := (each j).2 (ent j) r (hh j) hr (List.any_eq_false.2 fun l _ => by
      obtain ⟨rl, hrl, -⟩ := locs l (ent l) (hh l)
      rw [entryInbox_live noCoalition _ _ _ (honest l) (hh l) hrl]
      unfold reshareOut
      split_ifs <;> simp [Msg.isAbort, elementCodec])
    exact ⟨_, reached.eq_of_settled (Settled.of_pure _ _), rfl, rfl⟩
  choose y hy yent ylabel using xent
  have yuniq : ∀ j a, x.1.2 j = some a → a = y j := fun j a ha =>
    Option.some.inj (ha.symm.trans (hy j))
  obtain ⟨-, settled, hfent⟩ := coinRound_value real K 1 0
    (fun y : HeadEntry C P E × (Shares C E × Shares C E) × RunState C => y.1.1.ctx)
    (fun y => y.2.2.label)
    (fun y τ => some (y.1, ((conv K y.1.1.ctx y.2.1.1 0, conv K y.1.1.ctx y.2.1.1 1,
      conv K y.1.1.ctx y.2.1.2 0, conv K y.1.1.ctx y.2.1.2 1), τ),
      ({ y.2.2 with label := y.2.2.label + 1 } : RunState C)))
    (frontCoinAt (hiddenHash real noCoalition) K N)
    (frontCoinAt_eq (hiddenHash real noCoalition) K N) x f hf (fun j => ⟨_, hy j⟩)
    (fun j a ha => by rw [yuniq j a ha, yent j]; exact self j) (frontLabel R pre N)
    (fun j a ha => by rw [yuniq j a ha, ylabel j, label j, frontLabel]) R.dealing.seed
    (fun j a T ha hT => by rw [yuniq j a ha, yent j]; exact keys j T hT)
  have cells := fun T => settled_termDraw real K (settled T _ (holders_nonempty T).choose_spec)
  refine ⟨fun T j => (cells T).1 _ ?_, fun i z hz => ?_, fun i j zi zj hi hj => ?_⟩
  · have := j.isLt
    omega
  swap
  · rw [hfent i (y i) (hy i)] at hi
    rw [hfent j (y j) (hy j)] at hj
    obtain rfl := Option.some.inj hi
    obtain rfl := Option.some.inj hj
    rfl
  rw [hfent i (y i) (hy i)] at hz
  obtain rfl := Option.some.inj hz
  simp only [backChallenge]
  rw [vector, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range Nat.one_pos,
    Option.map_some, Option.getD_some]
  unfold coinValue coinCell
  exact Finset.sum_congr rfl fun T _ => (cells T).2 0 Nat.one_pos

/-- After a live head with a claim of one product, the shares of the last `OpenSh` after the front
are shares of a true product. -/
private theorem frontShares [CharP E 2] (R : Run C P) (empty : R.D = noCoalition) (pre : Program P)
    (N : ℕ) (h : HeadCut C P E (World hs C) (liftNet (honestNet : NetAdversary hs C E)).State)
    (hl : HalvingLive real K R pre N (halvings N - sliceBits) h)
    (length : halvedLength^[halvings N - sliceBits] (sliceWidth N) = 1)
    (f : FrontCut C P E (World hs C) (liftNet (honestNet : NetAdversary hs C E)).State)
    (hf : f ∈ support (frontPhase (hiddenHash real R.D) K R.D (liftNet honestNet) N h)) :
    SharesReady K f.1.2 := by
  obtain ⟨c, e, -, -, -, ent, hh, -, cl⟩ := hl
  obtain ⟨self, keys, pairKeys, label, -, -, a, b, hA, hB, claim⟩ := cl
  rw [length, Finset.sum_range_one] at claim
  have honest : ∀ i : C.Party, i ∉ (noCoalition (C := C)).1 := fun i => by simp [noCoalition]
  rw [empty] at hf
  rw [support_eq_of_evalDistEq (frontPhase_eq (hiddenHash real noCoalition) K N noCoalition
    (liftNet honestNet) h)] at hf
  simp only [support_bind, Set.mem_iUnion] at hf
  obtain ⟨x, hx, hf⟩ := hf
  obtain ⟨-, rs, sent, -, locs, each⟩ := cutPhase_oneRound_facts noCoalition
    (frontLoc (hiddenHash real noCoalition) K) (frontOut (hiddenHash real noCoalition) K)
    (frontPost (hiddenHash real noCoalition) K) honest (liftNet honestNet) 0 _
    (fun x => frontReshareAt_eq _ K x) h x hx
  have draws : ∀ i, ∃ w r, rs i = some (w, r) ∧
      Settled x.2 (checkDraws (hiddenHash real noCoalition) K (ent i).1.ctx 1 2 (ent i).2.2.label) w ∧
      Settled x.2 (checkDraws (hiddenHash real noCoalition) K (ent i).1.ctx 0 2
        ((ent i).2.2.label + 1)) r := by
    intro i
    obtain ⟨p, hp, reached⟩ := locs i (ent i) (hh i)
    have st := reached.settled (by
      unfold frontLoc
      refine allQueriesSatisfy_bind (cachedOnly_checkDraws real K _ _ _ _) fun _ => ?_
      rw [map_eq_bind_pure_comp]
      exact allQueriesSatisfy_bind (cachedOnly_checkDraws real K _ _ _ _) fun _ =>
        allQueriesSatisfy_pure _ _)
    unfold frontLoc at st
    obtain ⟨w, hw, rest⟩ := Settled.bind_inv st
    rw [map_eq_bind_pure_comp] at rest
    obtain ⟨r, hr, last⟩ := Settled.bind_inv rest
    simp only [Function.comp_apply] at last
    obtain rfl := Settled.unique last (Settled.of_pure _ _)
    exact ⟨w, r, hp, hw, hr⟩
  choose wd rd hrs hwd hrd using draws
  let inbox : C.Party → Mail C E := fun i => entryInbox noCoalition
    (frontLoc (hiddenHash real noCoalition) K) (frontOut (hiddenHash real noCoalition) K)
    (frontPost (hiddenHash real noCoalition) K) h.1.2 rs sent i
  have inH : ∀ i j, j ≠ i → inbox i j = reshareOut (hiddenHash real noCoalition) K
      (ent j).1.ctx (frontValues K (ent j) (wd j).1) 2 (rd j) i := fun i j _ => by
    dsimp only [inbox]
    rw [entryInbox_live noCoalition _ _ _ (honest j) (hh j) (hrs j)]
    rfl
  let p : C.Party → Shares C E := fun i => reshareZ (hiddenHash real noCoalition) K (ent i).1.ctx
    (frontValues K (ent i) (wd i).1) 2 (rd i) (inbox i)
  have xent : ∀ j, x.1.2 j = some (ent j, ((wd j).1, p j),
      reshareRun (hiddenHash real noCoalition) K (ent j).1.ctx 2 (p j)
        ({ (ent j).2.2 with label := (ent j).2.2.label + 1 } : RunState C)) := by
    intro j
    have noAbort : (C.parties.any fun l => Msg.isAbort (inbox j l)) = false := by
      simp only [List.any_eq_false]
      intro l _
      dsimp only [inbox]
      rw [entryInbox_live noCoalition _ _ _ (honest l) (hh l) (hrs l)]
      unfold frontOut reshareOut
      split_ifs <;> simp [Msg.isAbort, elementCodec]
    have reached := (each j).2 _ _ (hh j) (hrs j) noAbort
    unfold frontPost at reached
    exact reached.eq_of_settled (Settled.of_pure _ _)
  have xuniq : ∀ j y, x.1.2 j = some y → y = (ent j, ((wd j).1, p j),
      reshareRun (hiddenHash real noCoalition) K (ent j).1.ctx 2 (p j)
        ({ (ent j).2.2 with label := (ent j).2.2.label + 1 } : RunState C)) := fun j y hy =>
    Option.some.inj (hy.symm.trans (xent j))
  have terms : ∀ T i j, i ∈ C.holders T → j ∈ C.holders T → ∀ g < 2,
      (rd i).1 T g = (rd j).1 T g := by
    intro T i j hi hj g _
    have hi' : (ent i).1.ctx.self ∈ C.holders T := (self i).symm ▸ hi
    have hj' : (ent j).1.ctx.self ∈ C.holders T := (self j).symm ▸ hj
    rw [checkDraws_term K _ _ _ _ _ _ _ (hrd i) T hi', checkDraws_term K _ _ _ _ _ _ _
      (hrd j) T hj', keys i T hi, keys j T hj, label i, label j]
  have masks : ∀ T i j, i ∈ C.holders T → j ∈ C.holders T → (wd i).1 T = (wd j).1 T := by
    intro T i j hi hj
    have hi' : (ent i).1.ctx.self ∈ C.holders T := (self i).symm ▸ hi
    have hj' : (ent j).1.ctx.self ∈ C.holders T := (self j).symm ▸ hj
    rw [checkDraws_term K _ _ _ _ _ _ _ (hwd i) T hi', checkDraws_term K _ _ _ _ _ _ _
      (hwd j) T hj', keys i T hi, keys j T hj, label i, label j]
  have pairs : ∀ i j, i ≠ j → ∀ g < 2, (rd i).2 j g = (rd j).2 i g := by
    intro i j hij g _
    have hj' : j ≠ (ent i).1.ctx.self := (self i).symm ▸ Ne.symm hij
    have hi' : i ≠ (ent j).1.ctx.self := (self j).symm ▸ hij
    rw [checkDraws_pair K _ _ _ _ _ _ _ (hrd i) j hj', checkDraws_pair K _ _ _ _ _ _ _
      (hrd j) i hi', pairKeys i j (Ne.symm hij), pairKeys j i hij, label i, label j]
    have e1 : C.pairOf (ent i).1.ctx.self j (Ne.symm hj') = C.pairOf i j hij := by
      simp only [self]
    have e2 : C.pairOf (ent j).1.ctx.self i (Ne.symm hi') = C.pairOf i j hij := by
      simp only [self]
      exact pairOf_comm' j i (Ne.symm hij)
    rw [e1, e2, pairOf_comm' j i (Ne.symm hij)]
  have pAgree : ∀ T i k, i ∈ C.holders T → k ∈ C.holders T → ∀ g, p i T g = p k T g :=
    fun T i k hi hk g => reshareZ_same (hiddenHash real noCoalition) K (fun i => (ent i).1.ctx)
      (fun i => frontValues K (ent i) (wd i).1) 2 rd inbox self inH terms T i k hi hk g
  have pTotal : ∀ g < 2, ∑ T, p (K.owner T) T g = ∑ i, frontValues K (ent i) (wd i).1 g :=
    fun g hg => reshareZ_total (hiddenHash real noCoalition) K (fun i => (ent i).1.ctx)
      (fun i => frontValues K (ent i) (wd i).1) 2 rd inbox self inH terms pairs g hg
  let wc : Shares C E := fun T => (wd (K.owner T)).1 T
  have hW : ∀ g, IsShamir K (fun i => conv K (ent i).1.ctx (wd i).1 g) (∑ T, wc T g) := fun g =>
    (isShamir_conv K wc g (fun i => (ent i).1.ctx) self).congr (fun i =>
      (conv_congr_held K _ _ _ g fun T hT =>
        congrFun (masks T i (K.owner T) ((self i) ▸ hT) (K.owner_held T)) g).symm) rfl
  let pc : Shares C E := fun T => p (K.owner T) T
  have convP : ∀ i g, conv K (ent i).1.ctx (p i) g = conv K (ent i).1.ctx pc g := fun i g =>
    conv_congr_held K _ _ _ g fun T hT => pAgree T i (K.owner T) ((self i) ▸ hT)
      (K.owner_held T) g
  have t0 : ∑ T, pc T 0 = (∑ T, wc T 0) * ∑ T, wc T 1 := by
    refine (pTotal 0 (by omega)).trans ?_
    simp only [frontValues, productValues, frontProducts, List.getElem?_cons_zero]
    have := sum_productShare_shamir K (fun i => (ent i).1.ctx) self
      (fun i _ => conv K (ent i).1.ctx (wd i).1 0) (fun i _ => conv K (ent i).1.ctx (wd i).1 1)
      (fun _ => ∑ T, wc T 0) (fun _ => ∑ T, wc T 1) 1 (fun _ => hW 0) (fun _ => hW 1)
    rw [Finset.sum_range_one] at this
    exact this
  have t1 : ∑ T, pc T 1 = (∑ T, wc T 0 + a 0) * (∑ T, wc T 1 + b 0) := by
    refine (pTotal 1 (by omega)).trans ?_
    simp only [frontValues, productValues, frontProducts, List.getElem?_cons_succ,
      List.getElem?_cons_zero]
    have := sum_productShare_shamir K (fun i => (ent i).1.ctx) self
      (fun i _ => conv K (ent i).1.ctx (wd i).1 0 + (ent i).2.1.1 0)
      (fun i _ => conv K (ent i).1.ctx (wd i).1 1 + (ent i).2.1.2.1 0)
      (fun _ => ∑ T, wc T 0 + a 0) (fun _ => ∑ T, wc T 1 + b 0) 1
      (fun _ => (hW 0).add (hA 0)) (fun _ => (hW 1).add (hB 0))
    rw [Finset.sum_range_one] at this
    exact this
  have share0 := (isShamir_conv K pc 0 (fun i => (ent i).1.ctx) self).congr
    (fun i => (convP i 0).symm) t0
  have share1 := (isShamir_conv K pc 1 (fun i => (ent i).1.ctx) self).congr
    (fun i => (convP i 1).symm) t1
  obtain ⟨-, -, hfent⟩ := coinRound_value real K 1 0
    (fun y : HeadEntry C P E × (Shares C E × Shares C E) × RunState C => y.1.1.ctx)
    (fun y => y.2.2.label)
    (fun y τ => some (y.1, ((conv K y.1.1.ctx y.2.1.1 0, conv K y.1.1.ctx y.2.1.1 1,
      conv K y.1.1.ctx y.2.1.2 0, conv K y.1.1.ctx y.2.1.2 1), τ),
      ({ y.2.2 with label := y.2.2.label + 1 } : RunState C)))
    (frontCoinAt (hiddenHash real noCoalition) K N)
    (frontCoinAt_eq (hiddenHash real noCoalition) K N) x f hf (fun j => ⟨_, xent j⟩)
    (fun j y hy => by rw [xuniq j y hy]; exact self j) (frontLabel R pre N)
    (fun j y hy => by
      rw [xuniq j y hy]
      show (ent j).2.2.label + 1 + 1 = frontLabel R pre N
      rw [label j, frontLabel]) R.dealing.seed
    (fun j y T hy hT => by rw [xuniq j y hy]; exact keys j T hT)
  obtain ⟨τ, hτ⟩ : ∃ τ : List E, ∀ l, ∃ run, f.1.2 l = some (ent l,
      ((conv K (ent l).1.ctx (wd l).1 0, conv K (ent l).1.ctx (wd l).1 1,
        conv K (ent l).1.ctx (p l) 0, conv K (ent l).1.ctx (p l) 1), τ), run) :=
    ⟨_, fun l => ⟨_, hfent l _ (xent l)⟩⟩
  have two : (2 : E) = 0 := CharTwo.two_eq_zero
  have h0 := (hW 0).add (((hW 0).add (hA 0)).mul_left (τ.getD 0 0))
  have h1 := (hW 1).add (((hW 1).add (hB 0)).mul_left (τ.getD 0 0))
  have h2 := (share0.add (((claim.add share0).add share1).mul_right (τ.getD 0 0))).add
    (share1.mul_right (τ.getD 0 0 ^ 2))
  refine sharesReady_of_isShamir K f.1.2 (h0.congr (fun l => ?_) rfl) (h1.congr (fun l => ?_) rfl)
    (h2.congr (fun l => ?_) ?_)
  all_goals try (obtain ⟨run, hl⟩ := hτ l; simp only [backShare, hl, Option.map_some,
    Option.getD_some, backValues, backChallenge])
  linear_combination (a 0 * b 0 * τ.getD 0 0) * two

/-- Repeated halving of a positive length leaves a single entry. -/
theorem halvedLength_iterate_halvingSteps (n : ℕ) (pos : 1 ≤ n) :
    halvedLength^[halvingSteps n] n = 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rw [halvingSteps]
  split_ifs with big
  · rw [Function.iterate_succ_apply]
    exact ih _ (by unfold halvedLength; split_ifs <;> omega)
      (by unfold halvedLength; split_ifs <;> omega)
  · rw [Function.iterate_zero_apply]
    omega

private theorem sliceWidth_pos {N : ℕ} (pos : 0 < N) : 0 < sliceWidth N := by
  unfold sliceWidth sliceLength
  have words : 0 < 2 ^ wordBits := by positivity
  have slices : 0 < 2 ^ sliceBits := by positivity
  have x1 : 0 < (N + 2 ^ wordBits - 1) / 2 ^ wordBits := Nat.div_pos (by omega) words
  have x2 : 0 < ((N + 2 ^ wordBits - 1) / 2 ^ wordBits + 2 ^ sliceBits - 1) / 2 ^ sliceBits :=
    Nat.div_pos (by omega) slices
  exact Nat.mul_pos words (by omega)

variable (E) in
/-- **Completeness after the front.** The front preserves the honest completeness invariant. For a
clean state with no tuple bits, its shares encode a true product. -/
def FrontReady (P : Type) : Prop :=
  ∀ R : Run C P, R.Proper → R.D = noCoalition → ∀ (s : Sym) (pre : Program P),
    pre ++ [.check] <+: R.program → pre.symFrom Sym.start = some s →
    s.stage = .rerandomized → ∀ h, HalvingLive real K R pre s.tupleBits
      (halvings s.tupleBits - sliceBits) h →
      ∀ f ∈ support (frontPhase (hiddenHash real R.D) K R.D (liftNet honestNet) s.tupleBits h),
        R.CompleteInv real _ (pre ++ [.check]) ((f.1.1, fun i => (f.1.2 i).map frontState), f.2) ∧
          (Clean R.D (fun i => (f.1.2 i).map frontState) → s.tupleBits = 0 → SharesReady K f.1.2)

private theorem frontSupport_of_ready [CharP E 2] (ready : FrontReady E real K P) :
    FrontSupport E real K P := by
  intro R proper empty s pre isPrefix symPre stage h hh f hf
  obtain ⟨cached, chall, same⟩ := frontCoin_facts real K R empty pre s.tupleBits h hh f hf
  obtain ⟨inv, shares⟩ := ready R proper empty s pre isPrefix symPre stage h hh f hf
  refine ⟨cached, chall, fun test => ⟨inv, test, fun clean => ⟨fun i j zi zj hi hj => ?_,
    ?_⟩⟩⟩
  · unfold backWeights
    rw [same i j zi zj hi hj]
  rcases Nat.eq_zero_or_pos s.tupleBits with zero | pos
  · exact shares clean zero
  refine frontShares real K R empty pre s.tupleBits h hh ?_ f hf
  rw [halvings, Nat.add_sub_cancel_left]
  exact halvedLength_iterate_halvingSteps _ (sliceWidth_pos pos)

end Facts

open EthLib.Cryptography.HashSig (HashSpec) in
/-- Completeness of the real run follows from the completeness conditions at the front of the
tail. -/
theorem Run.complete_romHash_of_ready {C : Committee} {E P : Type} [Field E] [Algebra Bit E]
    [CharP E 2] [Fintype E] (K : Constants C E) (aes : Aes) (mode : ReshareMode)
    (ready : FrontReady E (romHash C aes) K P) (R : Run C P) (proper : R.Proper)
    (empty : R.D = noCoalition) :
    (R.completeFrame (romHash C aes) (E := E)).Keeps (hiddenHash (romHash C aes) R.D) K mode
      Sym.start [] R.program
      (Program.sumFrom (fun s i => i.completeError (fun s => Instr.abortError (P := P) E s .check) s)
        Sym.start R.program) :=
  Run.complete_romHash_of_support K aes mode (frontSupport_of_ready (romHash C aes) K ready) R proper
    empty

end ThresholdLeanXmss.Mpc
