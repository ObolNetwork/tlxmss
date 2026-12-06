module

public import ThresholdLeanXmssDkg.Proofs.Mpc.HonestExecution.CompleteBack

/-!
# The PRSS draws of the check in an honest run

With no corrupt operator, each stream of the check comes from the stream oracle.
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
  {C : Committee} {E : Type}

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
private theorem allQueriesSatisfy_mapM {κ : Type} {spec : OracleSpec κ} {α β : Type} (P : κ → Prop)
    (f : α → OracleComp spec β) :
    ∀ l : List α, (∀ a ∈ l, AllQueriesSatisfy (f a) P) → AllQueriesSatisfy (l.mapM f) P
  | [], _ => by simp
  | a :: l, h => by
    rw [List.mapM_cons]
    exact allQueriesSatisfy_bind (h a (by simp)) fun _ =>
      allQueriesSatisfy_bind (allQueriesSatisfy_mapM P f l fun b hb => h b (by simp [hb]))
        fun _ => allQueriesSatisfy_pure _ _

/-- Each name of a term or of a pair is hidden from the empty coalition. -/
private def HiddenName (name : KeyName C) : Prop :=
  match name with
  | .parameter => False
  | _ => True

section Draws

variable (real : Hash C (OracleComp (unifSpec + hs))) [Field E] [Algebra Bit E]
  (K : Constants C E)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
/-- With no corrupt operator, a stream of a term or a pair comes from the stream oracle. -/
private theorem cachedOnly_stream (name : KeyName C) (hname : HiddenName name) (key : Seed)
    (ρ idx position : ℕ) :
    AllQueriesSatisfy ((hiddenHash real noCoalition).stream name key ρ idx position)
      fun t => t.isRight = true := by
  have hidden : Hidden (noCoalition (C := C)) name := by
    cases name with
    | parameter => exact hname.elim
    | term T => simp [Hidden, KnownTo, noCoalition]
    | pair p => simp [Hidden, noCoalition]
  simp only [hiddenHash, ite_eq_left hidden]
  exact (allQueriesSatisfy_query_iff _ _).2 rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- With no corrupt operator, the PRSS draws of a round of the check come from the stream oracle. -/
theorem cachedOnly_checkDraws (ctx : Context C) (idx count ρ : ℕ) :
    AllQueriesSatisfy (checkDraws (hiddenHash real noCoalition) K ctx idx count ρ)
      fun t => t.isRight = true := by
  have prg : ∀ name, HiddenName name → ∀ key count',
      AllQueriesSatisfy ((elementCodec (hiddenHash real noCoalition) K).draw name key ρ idx count')
        fun t => t.isRight = true := by
    intro name hname key count'
    simp only [elementCodec, prgBits, bind_assoc, pure_bind]
    exact allQueriesSatisfy_bind (allQueriesSatisfy_mapM _ _ _ fun position _ =>
      cachedOnly_stream real name hname key ρ idx position) fun _ => allQueriesSatisfy_pure _ _
  unfold checkDraws
  refine allQueriesSatisfy_bind (allQueriesSatisfy_mapM _ _ _ fun T _ => ?_) fun _ =>
    allQueriesSatisfy_bind (allQueriesSatisfy_mapM _ _ _ fun j _ => ?_) fun _ =>
      allQueriesSatisfy_pure _ _
  · split_ifs
    · exact prg (.term T) trivial _ _
    · exact allQueriesSatisfy_pure _ _
  · split_ifs
    · exact allQueriesSatisfy_pure _ _
    · exact prg (.pair _) trivial _ _

omit [Field E] [Algebra Bit E] in
/-- With no corrupt operator, one stream value adds at most its stream input, with the label `ρ`. -/
private theorem stream_grow (name : KeyName C) (hname : HiddenName name) (key : Seed)
    (ρ idx position : ℕ) (w : World hs C) (z : Bit × World hs C)
    (h : z ∈ support ((simulateQ worldImpl
      ((hiddenHash real noCoalition).stream name key ρ idx position)).run w)) :
    Grow ρ w z.2 := by
  have hidden : Hidden (noCoalition (C := C)) name := by
    cases name with
    | parameter => exact hname.elim
    | term T => simp [Hidden, KnownTo, noCoalition]
    | pair p => simp [Hidden, noCoalition]
  refine ⟨run_support_le _ _ _ h, fun x hx => ?_⟩
  have e : (simulateQ worldImpl ((hiddenHash real noCoalition).stream name key ρ idx position)).run w =
      (fun r => (r.1, (w.1, r.2))) <$>
        ((StreamInput C →ₒ Bit).randomOracle ((name, key), ρ, idx, position)).run w.2 := by
    simp [hiddenHash, hidden, worldImpl]
  rw [e] at h
  cases hc : w.2 ((name, key), ρ, idx, position) with
  | none =>
    rw [QueryImpl.withCaching_run_none _ hc] at h
    simp only [support_map, Set.mem_image] at h
    obtain ⟨r, ⟨u, _, rfl⟩, rfl⟩ := h
    have hx' : ((w.2.cacheQuery ((name, key), ρ, idx, position) u) x).isSome := hx
    rw [QueryCache.isSome_cacheQuery_apply_iff] at hx'
    rcases hx' with rfl | hx'
    · exact Or.inr rfl
    · exact Or.inl hx'
  | some v =>
    rw [QueryImpl.withCaching_run_some _ hc] at h
    simp only [map_pure, support_pure, Set.mem_singleton_iff] at h
    subst h
    exact Or.inl hx

/-- With no corrupt operator, a draw of elements adds at most stream inputs with the label `ρ`. -/
private theorem elementDraw_grow (name : KeyName C) (hname : HiddenName name) (key : Seed)
    (ρ idx count : ℕ) (w : World hs C) (z : (ℕ → E) × World hs C)
    (h : z ∈ support ((simulateQ worldImpl
      ((elementCodec (hiddenHash real noCoalition) K).draw name key ρ idx count)).run w)) :
    Grow ρ w z.2 := by
  simp only [elementCodec, prgBits, bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure,
    simulateQ_mapM, StateT.run_bind, support_bind, Set.mem_iUnion, StateT.run_pure, support_pure,
    Set.mem_singleton_iff] at h
  obtain ⟨p, hp, rfl⟩ := h
  exact mapM_grow (Grow ρ) (grow_refl ρ) (grow_trans ρ) _ _
    (fun position _ w' z' hz' => stream_grow real name hname key ρ idx position w' z' hz') w p hp

/-- With no corrupt operator, the PRSS draws of a round of the check at the label `ρ` add at most
stream inputs with the label `ρ`. -/
theorem checkDraws_grow (ctx : Context C) (idx count ρ : ℕ) (w : World hs C)
    (z : PrssOutput C E × World hs C)
    (h : z ∈ support ((simulateQ worldImpl
      (checkDraws (hiddenHash real noCoalition) K ctx idx count ρ)).run w)) :
    Grow ρ w z.2 := by
  unfold checkDraws at h
  simp only [simulateQ_bind, simulateQ_pure, simulateQ_mapM, StateT.run_bind, support_bind,
    Set.mem_iUnion, StateT.run_pure, support_pure, Set.mem_singleton_iff] at h
  obtain ⟨p, hp, q, hq, rfl⟩ := h
  refine grow_trans ρ _ _ _ (mapM_grow (Grow ρ) (grow_refl ρ) (grow_trans ρ) _ _
    (fun T _ w' z' hz' => ?_) w p hp) (mapM_grow (Grow ρ) (grow_refl ρ) (grow_trans ρ) _ _
    (fun j _ w' z' hz' => ?_) p.2 q hq)
  · split_ifs at hz'
    · exact elementDraw_grow real K (.term _) trivial _ ρ idx count w' z' hz'
    · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz'
      rw [hz']
      exact grow_refl ρ w'
  · split_ifs at hz'
    · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz'
      rw [hz']
      exact grow_refl ρ w'
    · exact elementDraw_grow real K (.pair _) trivial _ ρ idx count w' z' hz'

/-- In a round of the check with no corrupt operator and one label `ρ` of the live entries, the
world grows with new stream inputs of the label `ρ` only. -/
theorem checkRound_grow {ρ₀ α : Type} (idx count fuel : ℕ) (ctxOf : ρ₀ → Context C)
    (labelOf : ρ₀ → ℕ) (out : ρ₀ → PrssOutput C E → Mail C E)
    (post : ρ₀ → PrssOutput C E → Mail C E → Option α)
    (prog : ρ₀ → PartyM (StreamWorld hs C) C E RealSpec α)
    (c : ((liftNet (honestNet : NetAdversary hs C E)).State × (C.Party → Option ρ₀)) × World hs C)
    (z : ((liftNet (honestNet : NetAdversary hs C E)).State × (C.Party → Option α)) × World hs C)
    (hx : ∀ e, prog e = oneRound (checkDraws (hiddenHash real noCoalition) K (ctxOf e) idx count
        (labelOf e)) (out e) (fun rz inbox => pure (post e rz inbox)))
    (hz : z ∈ support (cutPhase noCoalition (liftNet honestNet) (fuel + 1) prog c))
    (ρ : ℕ) (label : ∀ i e, c.1.2 i = some e → labelOf e = ρ) : Grow ρ c.2 z.2 :=
  cutPhase_oneRound_world (ρ := PrssOutput C E) noCoalition
    (fun e => checkDraws (hiddenHash real noCoalition) K (ctxOf e) idx count (labelOf e)) out
    (fun e rz inbox => pure (post e rz inbox)) (Grow ρ) (grow_refl ρ) (grow_trans ρ)
    (liftNet honestNet) fuel prog c z hx
    (fun state sent w y hy => by rw [← honestNet_world state sent w y hy]; exact grow_refl ρ w)
    (fun i e he w p hp => by
      rw [← label i e he]; exact checkDraws_grow real K (ctxOf e) idx count (labelOf e) w p hp)
    (fun _ _ _ _ _ w p hp => by
      rw [← world_eq_of_mem_support_pure w _ p hp]; exact grow_refl ρ w)
    hz

/-- The term values of PRSS draws that read only cached values are the cached draws of the held
terms. -/
theorem checkDraws_term (hash : Hash C (OracleComp (unifSpec + StreamWorld hs C)))
    (ctx : Context C) (idx count ρ : ℕ) (W : World hs C) (rz : PrssOutput C E)
    (h : Settled W (checkDraws hash K ctx idx count ρ) rz) (T : C.Term)
    (hT : ctx.self ∈ C.holders T) :
    rz.1 T = settledValue W ((elementCodec hash K).draw (.term T) (ctx.prss.term T) ρ idx count)
      fun _ => 0 := by
  unfold checkDraws at h
  obtain ⟨r, hr, rest⟩ := Settled.bind_inv h
  obtain ⟨Z, -, hz⟩ := Settled.bind_inv rest
  obtain rfl := Settled.unique hz (Settled.of_pure W _)
  obtain ⟨-, rfl⟩ := Settled.mapM_inv (fun _ => 0) C.terms hr
  simp only [List.getD_eq_getElem?_getD, getElem?_map_idxOf _ (mem_terms T), Option.getD_some,
    ite_eq_left hT]

/-- A settled round of PRSS draws has a settled draw of each held term. -/
private theorem checkDraws_term_settled (hash : Hash C (OracleComp (unifSpec + StreamWorld hs C)))
    (ctx : Context C) (idx count ρ : ℕ) (W : World hs C) (rz : PrssOutput C E)
    (h : Settled W (checkDraws hash K ctx idx count ρ) rz) (T : C.Term)
    (hT : ctx.self ∈ C.holders T) :
    Settled W ((elementCodec hash K).draw (.term T) (ctx.prss.term T) ρ idx count) (rz.1 T) := by
  rw [checkDraws_term K hash ctx idx count ρ W rz h T hT]
  unfold checkDraws at h
  obtain ⟨r, hr, -⟩ := Settled.bind_inv h
  have each := (Settled.mapM_inv (fun _ => (0 : E)) C.terms hr).1 T (mem_terms T)
  simp only [ite_eq_left hT] at each
  exact each

/-- In a round of a coin of the check with no corrupt operator, all operators live, one label and
the dealt keys of the held terms, every operator opens the sum of the settled draws of the terms. -/
theorem coinRound_value [CharP E 2] {ρ₀ α : Type} (count fuel : ℕ) (ctxOf : ρ₀ → Context C)
    (labelOf : ρ₀ → ℕ) (k : ρ₀ → List E → Option α)
    (prog : ρ₀ → PartyM (StreamWorld hs C) C E RealSpec α)
    (hx : ∀ e, prog e = oneRound (checkDraws (hiddenHash real noCoalition) K (ctxOf e) 1 count
        (labelOf e)) (fun rz => openShOut (ctxOf e) (conv K (ctxOf e) rz.1) count)
      (fun rz inbox => pure (if openShOk K (ctxOf e) (conv K (ctxOf e) rz.1) count inbox then
        k e (vector count (openShValue K (ctxOf e) (conv K (ctxOf e) rz.1) inbox))
        else none)))
    (c : ((liftNet (honestNet : NetAdversary hs C E)).State × (C.Party → Option ρ₀)) × World hs C)
    (z : ((liftNet (honestNet : NetAdversary hs C E)).State × (C.Party → Option α)) × World hs C)
    (hz : z ∈ support (cutPhase noCoalition (liftNet honestNet) (fuel + 1) prog c))
    (live : ∀ i, ∃ e, c.1.2 i = some e) (self : ∀ i e, c.1.2 i = some e → (ctxOf e).self = i)
    (ρ : ℕ) (label : ∀ i e, c.1.2 i = some e → labelOf e = ρ) (seeds : C.Term → Seed)
    (keys : ∀ i e T, c.1.2 i = some e → i ∈ C.holders T → (ctxOf e).prss.term T = seeds T) :
    Grow ρ c.2 z.2 ∧ (∀ T i, i ∈ C.holders T → Settled z.2
      ((elementCodec (hiddenHash real noCoalition) K).draw (.term T) (seeds T) ρ 1 count)
      (settledValue z.2 ((elementCodec (hiddenHash real noCoalition) K).draw (.term T) (seeds T) ρ 1
        count) fun _ => 0)) ∧
      ∀ j e, c.1.2 j = some e → z.1.2 j = k e (vector count fun g => ∑ T,
        settledValue z.2 ((elementCodec (hiddenHash real noCoalition) K).draw (.term T) (seeds T) ρ 1
          count) (fun _ => 0) g) := by
  have grow := checkRound_grow real K 1 count fuel ctxOf labelOf
    (fun e rz => openShOut (ctxOf e) (conv K (ctxOf e) rz.1) count)
    (fun e rz inbox => if openShOk K (ctxOf e) (conv K (ctxOf e) rz.1) count inbox then
      k e (vector count (openShValue K (ctxOf e) (conv K (ctxOf e) rz.1) inbox)) else none)
    prog c z hx hz ρ label
  have honest : ∀ i : C.Party, i ∉ (noCoalition (C := C)).1 := fun i => by simp [noCoalition]
  obtain ⟨le, rs, sent, -, locs, each⟩ := cutPhase_oneRound_facts (ρ := PrssOutput C E) noCoalition
    (fun e => checkDraws (hiddenHash real noCoalition) K (ctxOf e) 1 count (labelOf e))
    (fun e rz => openShOut (ctxOf e) (conv K (ctxOf e) rz.1) count)
    (fun e rz inbox => pure (if openShOk K (ctxOf e) (conv K (ctxOf e) rz.1) count inbox then
      k e (vector count (openShValue K (ctxOf e) (conv K (ctxOf e) rz.1) inbox))
      else none)) honest (liftNet honestNet) fuel prog (by exact hx) c z (by exact hz)
  let X : Shares C E := fun T => settledValue z.2
    ((elementCodec (hiddenHash real noCoalition) K).draw (.term T) (seeds T) ρ 1 count) fun _ => 0
  have draws : ∀ i e, c.1.2 i = some e → ∃ r, rs i = some r ∧
      conv K (ctxOf e) r.1 = conv K (ctxOf e) X := by
    intro i e he
    obtain ⟨r, hr, reached⟩ := locs i e he
    have settled := reached.settled (cachedOnly_checkDraws real K _ _ _ _)
    refine ⟨r, hr, funext fun g => Finset.sum_congr rfl fun T hT => ?_⟩
    have hiT : (ctxOf e).self ∈ C.holders T := (Finset.mem_filter.1 hT).2
    rw [checkDraws_term K _ _ _ _ _ _ _ settled T hiT, keys i e T he (self i e he ▸ hiT),
      label i e he]
  refine ⟨grow, fun T i hi => ?_, fun j e he => ?_⟩
  · obtain ⟨e, he⟩ := live i
    obtain ⟨r, -, reached⟩ := locs i e he
    have settled := checkDraws_term_settled K _ _ _ _ _ _ _
      (reached.settled (cachedOnly_checkDraws real K _ _ _ _)) T (self i e he ▸ hi)
    rw [keys i e T he hi, label i e he] at settled
    rw [settledValue_eq _ settled]
    exact settled
  obtain ⟨r, hr, hconv⟩ := draws j e he
  have hin : ∀ l, l ≠ (ctxOf e).self → entryInbox noCoalition
      (fun e => checkDraws (hiddenHash real noCoalition) K (ctxOf e) 1 count (labelOf e))
      (fun e rz => openShOut (ctxOf e) (conv K (ctxOf e) rz.1) count)
      (fun e rz inbox => (pure (if openShOk K (ctxOf e) (conv K (ctxOf e) rz.1) count inbox then
        k e (vector count (openShValue K (ctxOf e) (conv K (ctxOf e) rz.1) inbox))
        else none) : OracleComp (unifSpec + StreamWorld hs C) _)) c.1.2 rs sent j l =
      some (.elements (vector count (conv K (ctxOf (Classical.choose (live l))) X))) := by
    intro l hl
    have hel := Classical.choose_spec (live l)
    obtain ⟨rl, hrl, hconvl⟩ := draws l _ hel
    rw [entryInbox_live noCoalition _ _ _ (honest l) hel hrl]
    unfold openShOut
    rw [self l _ hel, ite_eq_right (by rw [self j e he] at hl; exact Ne.symm hl), hconvl]
  have noAbort : (C.parties.any fun l => Msg.isAbort (entryInbox noCoalition
      (fun e => checkDraws (hiddenHash real noCoalition) K (ctxOf e) 1 count (labelOf e))
      (fun e rz => openShOut (ctxOf e) (conv K (ctxOf e) rz.1) count)
      (fun e rz inbox => (pure (if openShOk K (ctxOf e) (conv K (ctxOf e) rz.1) count inbox then
        k e (vector count (openShValue K (ctxOf e) (conv K (ctxOf e) rz.1) inbox))
        else none) : OracleComp (unifSpec + StreamWorld hs C) _)) c.1.2 rs sent j l)) = false := by
    simp only [List.any_eq_false]
    intro l _
    obtain ⟨el, hel⟩ := live l
    obtain ⟨rl, hrl, -⟩ := draws l el hel
    rw [entryInbox_live noCoalition _ _ _ (honest l) hel hrl]
    unfold openShOut
    split_ifs <;> simp [Msg.isAbort]
  have opened := openSh_honest K (ctxOf e) (conv K (ctxOf e) r.1) count _
    (fun l => conv K (ctxOf (Classical.choose (live l))) X) (fun g => ∑ T, X T g)
    (fun g _ => by
      have hel := Classical.choose_spec (live (ctxOf e).self)
      rw [self j e he] at hel ⊢
      obtain rfl := Option.some.inj (he.symm.trans hel)
      rw [hconv])
    hin (fun g _ => isShamir_conv K X g (fun l => ctxOf (Classical.choose (live l)))
      fun l => self l _ (Classical.choose_spec (live l)))
  rw [((each j).2 e r he hr noAbort).eq_of_settled (Settled.of_pure _ _), ite_eq_left opened.1,
    vector_congr opened.2]

/-- In a round of a coin of the check with no corrupt operator, all operators live, one label and
the dealt keys of the held terms, every operator opens the same values. -/
theorem coinRound_common [CharP E 2] {ρ₀ α : Type} (count fuel : ℕ) (ctxOf : ρ₀ → Context C)
    (labelOf : ρ₀ → ℕ) (k : ρ₀ → List E → Option α)
    (prog : ρ₀ → PartyM (StreamWorld hs C) C E RealSpec α)
    (hx : ∀ e, prog e = oneRound (checkDraws (hiddenHash real noCoalition) K (ctxOf e) 1 count
        (labelOf e)) (fun rz => openShOut (ctxOf e) (conv K (ctxOf e) rz.1) count)
      (fun rz inbox => pure (if openShOk K (ctxOf e) (conv K (ctxOf e) rz.1) count inbox then
        k e (vector count (openShValue K (ctxOf e) (conv K (ctxOf e) rz.1) inbox))
        else none)))
    (c : ((liftNet (honestNet : NetAdversary hs C E)).State × (C.Party → Option ρ₀)) × World hs C)
    (z : ((liftNet (honestNet : NetAdversary hs C E)).State × (C.Party → Option α)) × World hs C)
    (hz : z ∈ support (cutPhase noCoalition (liftNet honestNet) (fuel + 1) prog c))
    (live : ∀ i, ∃ e, c.1.2 i = some e) (self : ∀ i e, c.1.2 i = some e → (ctxOf e).self = i)
    (ρ : ℕ) (label : ∀ i e, c.1.2 i = some e → labelOf e = ρ) (seeds : C.Term → Seed)
    (keys : ∀ i e T, c.1.2 i = some e → i ∈ C.holders T → (ctxOf e).prss.term T = seeds T) :
    Grow ρ c.2 z.2 ∧ ∃ value : ℕ → E, ∀ j e, c.1.2 j = some e → z.1.2 j = k e (vector count value) := by
  obtain ⟨grow, -, h⟩ := coinRound_value real K count fuel ctxOf labelOf k prog hx c z hz live self ρ
    label seeds keys
  exact ⟨grow, _, h⟩

variable {P : Type} (N : ℕ)

/-- The result of the first coin `τ` with its test at one entry. -/
def firstCoinOut (e : ExecState C P) (τ : List E) : Option (SliceEntry C P E) :=
  if ∀ b < sliceBits, τ.getD b 0 ≠ 0 then
    some (e, τ, sliceInit K N e τ, ({ e.run with label := e.run.label + 1 } : RunState C))
  else none

/-- In the first coin of an honest run with all operators live, every operator gets the result of
one common coin. -/
private theorem firstCoin_common [CharP E 2] (R : Run C P) (empty : R.D = noCoalition) (pre : Program P)
    (c : Cut C P (World hs C) (liftNet (honestNet : NetAdversary hs C E)).State)
    (inv : R.CompleteInv real _ pre c) (live : ∀ i, ∃ e, c.1.2 i = some e)
    (z : ((liftNet (honestNet : NetAdversary hs C E)).State × (C.Party → Option (SliceEntry C P E))) ×
      World hs C)
    (hz : z ∈ support (cutPhase R.D (liftNet honestNet) 1 (firstCoinAt (hiddenHash real R.D) K N) c)) :
    Grow (R.label pre) c.2 z.2 ∧ ∃ τ : List E, ∀ j e, c.1.2 j = some e → z.1.2 j = firstCoinOut K N e τ := by
  rw [empty] at hz
  obtain ⟨-, s, -, sched, -⟩ := inv
  obtain ⟨le, value, h⟩ := coinRound_common real K ((coins N + Nat.clog 2 (viewBitsOf N))) 0 (·.ctx) (·.run.label)
    (fun e τ => firstCoinOut K N e τ) (firstCoinAt (hiddenHash real noCoalition) K N)
    (fun e => by
      rw [firstCoinAt_eq]
      congr 1
      funext rz inbox
      unfold firstCoinOut
      by_cases ok : openShOk K e.ctx (conv K e.ctx rz.1) ((coins N + Nat.clog 2 (viewBitsOf N))) inbox <;> simp [ok])
    c z hz live (fun i e he => by rw [(sched i e he).1]; rfl) (R.label pre)
    (fun i e he => (sched i e he).2.2.2.2.2.2.2.1) R.dealing.seed
    (fun i e T he hT => by simp [(sched i e he).1, contextOf, prssOf, keysOn, hT])
  exact ⟨le, _, h⟩

variable (E) [Fintype E] in
/-- **First coin law**. From a live honest cut with an in-window label and enough coin elements,
the chance of an abort at the first coin is at most `coinFailure`. -/
def FirstCoinLaw (P : Type) : Prop :=
  ∀ (R : Run C P) (pre : Program P) (N : ℕ)
    (c : Cut C P (World hs C) (liftNet (honestNet : NetAdversary hs C E)).State),
    R.D = noCoalition → R.CompleteInv real _ pre c → (∀ i, ∃ e, c.1.2 i = some e) →
    R.window (R.label pre) → sliceBits ≤ coins N →
      Pr{let x ← (cutPhase R.D (liftNet honestNet) 1 (firstCoinAt (hiddenHash real R.D) K N) c)}[
        ∃ j, x.1.2 j = none] ≤ ENNReal.ofReal (coinFailure (E := E) (halvings N))

/-- After the first coin, every operator holds the result of one common coin that passed its
test, and the world grew with new stream inputs of the label `ρ` only. -/
def FirstCoinReady (ρ : ℕ) (c : Cut C P (World hs C) (liftNet (honestNet : NetAdversary hs C E)).State)
    (x : ((liftNet (honestNet : NetAdversary hs C E)).State × (C.Party → Option (SliceEntry C P E))) ×
      World hs C) : Prop :=
  Grow ρ c.2 x.2 ∧ ∃ τ : List E, (∀ b < sliceBits, τ.getD b 0 ≠ 0) ∧
    ∀ j e, c.1.2 j = some e →
      x.1.2 j = some (e, τ, sliceInit K N e τ, ({ e.run with label := e.run.label + 1 } : RunState C))

/-- By the law of the first coin, the first coin of an honest run with all operators live gives one
common coin that passed its test, except with probability `coinFailure`. -/
theorem firstCoin_complete [CharP E 2] [Fintype E] (law : FirstCoinLaw E real K P) (R : Run C P)
    (empty : R.D = noCoalition) (pre : Program P)
    (c : Cut C P (World hs C) (liftNet (honestNet : NetAdversary hs C E)).State)
    (inv : R.CompleteInv real _ pre c) (live : ∀ i, ∃ e, c.1.2 i = some e)
    (window : R.window (R.label pre)) (wide : sliceBits ≤ coins N) :
    Pr{let x ← (cutPhase R.D (liftNet honestNet) 1 (firstCoinAt (hiddenHash real R.D) K N) c)}[
      ¬ FirstCoinReady K N (R.label pre) c x] ≤ ENNReal.ofReal (coinFailure (E := E) (halvings N)) := by
  refine (prEvent_mono _ _ (fun x => (¬ FirstCoinReady K N (R.label pre) c x ∧ ∀ j, x.1.2 j ≠ none) ∨
    ∃ j, x.1.2 j = none) fun x h => ?_).trans ((prEvent_or_le _ _ _).trans ?_)
  · by_cases all : ∀ j, x.1.2 j ≠ none
    · exact Or.inl ⟨h, all⟩
    · push Not at all
      exact Or.inr all
  · rw [(prEvent_eq_zero_iff _ _).2 fun x hx => ?_, zero_add]
    · exact law R pre N c empty inv live window wide
    · rintro ⟨notReady, all⟩
      obtain ⟨le, τ, h⟩ := firstCoin_common real K N R empty pre c inv live x hx
      cases isEmpty_or_nonempty C.Party with
      | inl _ =>
        refine notReady ⟨le, List.replicate sliceBits 1, fun b hb => ?_, fun j => isEmptyElim j⟩
        simp [List.getD_eq_getElem?_getD, hb]
      | inr _ =>
      refine notReady ⟨le, τ, ?_, fun j e he => ?_⟩
      · obtain ⟨e, he⟩ := live (Classical.arbitrary C.Party)
        have hj := all (Classical.arbitrary C.Party)
        rw [h _ e he] at hj
        unfold firstCoinOut at hj
        split_ifs at hj with test
        · exact test
        · exact absurd rfl hj
      · have hj := all j
        rw [h j e he] at hj ⊢
        unfold firstCoinOut at hj ⊢
        split_ifs at hj ⊢ with test
        · rfl
        · exact absurd rfl hj

end Draws

end ThresholdLeanXmss.Mpc
