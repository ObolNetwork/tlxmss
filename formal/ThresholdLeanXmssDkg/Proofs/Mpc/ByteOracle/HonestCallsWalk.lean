module

public import ThresholdLeanXmssDkg.Proofs.Mpc.ByteOracle.HonestCalls

/-!
# Keyed byte calls of an instruction

If the operator starts with allowed keys and public steps avoid keyed cells, the executor uses
only allowed keys for its keyed byte calls.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.Hash.Keccak (lanesBytes)
open EthLib.Base (listEquivByteArray)
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

variable {C : Committee} {E P : Type}

/-! ## The keys of the keyed cells -/

/-- A coin, a stream call, or a byte call whose keyed cells have keys of `G`. -/
def KeyedIn (G : Seed → Prop) : (unifSpec + StreamWorld HashSpec C).Domain → Prop
  | .inr (.inl x) => ∀ k o, x = cellOf (C := C) (keyCell (C := C)) k o → G k
  | _ => True

/-- A PRF input is a keyed cell only under its own key. -/
theorem prfInput_eq_cellOf {key k : Seed} {x : Tsig.Point} {o : Option (KeyCell C)}
    (h : listEquivByteArray.symm (Tsig.prfInput key x) = cellOf (C := C) (keyCell (C := C)) k o) : k = key := by
  rcases o with _ | x' | ⟨x', message, J⟩
  · exact (prfInput_ne_streamKeyInput key x k h).elim
  · obtain ⟨rfl, rfl⟩ := Tprf.layout.prf_injective (listEquivByteArray.symm.injective h)
    rfl
  · change Tsig.tag "thlxmss-prf" ++ key.bytes.toList ++ x.encode.bytes.toList =
      Tsig.tag "thlxmss-mask" ++ k.bytes.toList ++ x'.encode.bytes.toList ++
        message.bytes.toList ++ Tsig.quorumBytes J at h
    simp only [List.append_assoc] at h
    exact (tag_append_ne (by decide) (by decide) (k := 8) (by decide) (by decide +kernel) _ _
      h).elim

/-- A stream cell is a keyed cell only under its own key. -/
private theorem streamCell_eq_cellOf {key k : Seed} {o : Option (KeyCell C)}
    (h : streamCell (C := C) key = cellOf (C := C) (keyCell (C := C)) k o) : k = key := by
  rcases o with _ | x | ⟨x, message, J⟩
  · exact (streamCell_injective h).symm
  · exact (prfInput_ne_streamKeyInput k x key h.symm).elim
  · exact (maskInput_ne_streamKeyInput k x message J key h.symm).elim

variable (G : Seed → Prop)

/-- A computation on the byte oracle whose keyed cells have keys of `G` keeps them in the world with
the stream oracle. -/
private theorem reach_liftStreams_keyedIn {β : Type} (oa : OracleComp (unifSpec + HashSpec) β)
    (h : AllQueriesSatisfy oa fun t => ∀ x, t = .inr x → ∀ k o, x = cellOf (C := C) (keyCell (C := C)) k o → G k) :
    Reach (KeyedIn G) (fun _ => True) (Dkg.liftStreams (C := C) oa) := by
  exact reach_of_allQueries _ (Dkg.allQueries_liftStreams h (fun _ _ => trivial) (fun x hx => hx x rfl))

/-- A byte call off the keyed cells has `KeyedIn`. -/
private theorem keyedIn_of_not_keyed {x : HashInput} (hx : ¬ KeyedCellInput (C := C) (keyCell (C := C)) x)
    (k : Seed) (o : Option (KeyCell C)) (e : x = cellOf (C := C) (keyCell (C := C)) k o) : G k :=
  (hx ⟨k, o, e⟩).elim

variable (aes : Aes) (D : Coalition C)

private theorem prf_keyedIn (key : Seed) (hk : G key) (x : Tsig.Point) :
    Reach (KeyedIn G) (fun _ => True) ((hiddenHash (romHash C aes) D).prf key x) := by
  refine reach_liftStreams_keyedIn G _ ?_
  rw [romHash_prf_eq]
  refine allQueries_map _ ((allQueriesSatisfy_query_iff _ _).2 fun y hy k o e => ?_)
  cases hy
  exact (prfInput_eq_cellOf e) ▸ hk

private theorem stream_keyedIn (name : KeyName C) (key : Seed) (hk : G key) (ρ idx position : ℕ) :
    Reach (KeyedIn G) (fun _ => True)
      ((hiddenHash (romHash C aes) D).stream name key ρ idx position) := by
  show Reach _ _ (if Hidden D name then _ else _)
  split_ifs
  · exact (reach_query_bind (spec := unifSpec + StreamWorld HashSpec C) (Pq := KeyedIn G)
      (Q := fun _ => True) (.inr (.inr ((name, key), ρ, idx, position))) pure trivial
      fun _ => trivial : _)
  · refine reach_liftStreams_keyedIn G _ ?_
    rw [romHash_stream_eq]
    refine allQueries_map _ ((allQueriesSatisfy_query_iff _ _).2 fun y hy k o e => ?_)
    cases hy
    exact (streamCell_eq_cellOf e) ▸ hk

private theorem romHash_copy_keyed (values : List Bit) :
    AllQueriesSatisfy ((romHash C aes).copy values)
      fun t => ∀ x, t = .inr x → ∀ k o, x = cellOf (C := C) (keyCell (C := C)) k o → G k := by
  rw [romHash_setup_eq aes (.copy values) _ rfl]
  refine allQueries_map _ ((allQueriesSatisfy_query_iff _ _).2 fun y hy k o e => ?_)
  cases hy
  exact keyedIn_of_not_keyed G (setupBytes_not_keyedCell (.copy values) fun _ => nofun) k o e

/-! ## The draws -/

private theorem reach_prgBits_keyedIn (name : KeyName C) (key : Seed) (hk : G key) (ρ idx count : ℕ) :
    Reach (KeyedIn G) (fun _ => True) (prgBits (hiddenHash (romHash C aes) D) name key ρ idx count) := by
  unfold prgBits
  exact reach_bind _ _ (reach_mapM _ (fun position => stream_keyedIn G aes D name key hk ρ idx position) _)
    fun _ _ => reach_pure trivial

private theorem bitCodec_keyedIn :
    CodecOk (KeyedIn G) (fun _ k => G k) (bitCodec (E := E) (hiddenHash (romHash C aes) D)) :=
  fun name key ρ idx count hk => reach_prgBits_keyedIn G aes D name key hk ρ idx count

private theorem elementCodec_keyedIn [Field E] [Algebra Bit E] (K : Constants C E) :
    CodecOk (KeyedIn G) (fun _ k => G k) (elementCodec (hiddenHash (romHash C aes) D) K) :=
  fun name key ρ idx _ hk =>
    reach_bind _ _ (reach_prgBits_keyedIn G aes D name key hk ρ idx _) fun _ _ => reach_pure trivial

private theorem rerandDraws_keyedIn (ctx : Context C) (hctx : CtxOk (fun _ k => G k) ctx) (ρ count : ℕ) :
    Reach (KeyedIn G) (fun _ => True)
      (rerandDraws (E := E) (hiddenHash (romHash C aes) D) ctx ρ count) := by
  unfold rerandDraws
  refine reach_bind _ _ (reach_mapM _ (fun T => ?_) _) fun _ _ =>
    reach_bind _ _ (reach_mapM _ (fun j => ?_) _) fun _ _ => reach_pure trivial
  · split_ifs with hT
    · exact bitCodec_keyedIn G aes D _ _ _ _ _ (hctx.1 T hT)
    · exact reach_pure trivial
  · split_ifs with hj
    · exact reach_pure trivial
    · exact bitCodec_keyedIn G aes D _ _ _ _ _ (hctx.2 j hj)

/-! ## The building blocks of `check` -/

section Blocks

variable [Field E] [Algebra Bit E] (K : Constants C E) (ctx : Context C)
  (hctx : CtxOk (fun _ k => G k) ctx)
include hctx

private theorem coin_keyedIn (count : ℕ) :
    ROk (KeyedIn G) ((realCheckBuildingBlocks (G := RealSpec) (hiddenHash (romHash C aes) D) K
      ctx).coin count) := by
  dsimp only [realCheckBuildingBlocks]
  refine (prssRandomness_ok (KeyedIn G) _ ctx hctx _ (elementCodec_keyedIn G aes D K) 1 count).seq
    fun r => ?_
  unfold coinWith
  exact (rOk_lift (openSh_ok _ K ctx _ _)).seq fun _ => rOk_pure _

private theorem extendMult_keyedIn (products : List (Product C E)) :
    ROk (KeyedIn G) ((realCheckBuildingBlocks (G := RealSpec) (hiddenHash (romHash C aes) D) K
      ctx).extendMult products) := by
  dsimp only [realCheckBuildingBlocks]
  refine (prssRandomness_ok (KeyedIn G) _ ctx hctx _ (elementCodec_keyedIn G aes D K) 0 _).seq
    fun r => ?_
  rcases r with ⟨r, Z⟩
  unfold reshare record
  exact (rOk_lift (pOk_exchange _)).seq fun _ => (rOk_modify _).seq fun _ => rOk_pure _

private theorem randElements_keyedIn (count : ℕ) :
    ROk (KeyedIn G) ((realCheckBuildingBlocks (G := RealSpec) (hiddenHash (romHash C aes) D) K
      ctx).randElements count) := by
  dsimp only [realCheckBuildingBlocks]
  exact prssRandomness_ok (KeyedIn G) _ ctx hctx _ (elementCodec_keyedIn G aes D K) 1 count

private theorem compareMult_keyedIn {d : ℕ} (r : Fin d → E) (products : List (Product C E)) :
    ROk (KeyedIn G) (compareMult (hiddenHash (romHash C aes) D) K ctx r products) := by
  unfold compareMult
  refine rOk_get.seq fun _ =>
    (prssRandomness_ok (KeyedIn G) _ ctx hctx _ (elementCodec_keyedIn G aes D K) 0 _).seq fun r => ?_
  rcases r with ⟨r, Z⟩
  unfold reshareExtra record
  exact (((rOk_lift (pOk_exchange _)).seq fun _ => (rOk_modify _).seq fun _ => rOk_pure _).seq
    fun _ => (rOk_lift (pOk_require _)).seq fun _ => rOk_pure _)

private theorem checkViews_keyedIn (tuples : List (Tuple C)) :
    ROk (KeyedIn G) (checkViews (hiddenHash (romHash C aes) D) K ctx
        (realCheckBuildingBlocks (hiddenHash (romHash C aes) D) K ctx) tuples) := by
  unfold checkViews
  dsimp only
  split_ifs
  · exact rOk_pure _
  apply (coin_keyedIn G aes D K ctx hctx _).seq
  intro τ
  apply (rOk_lift (pOk_require _)).seq
  intro _
  refine (rOk_foldlM _ (fun acc j => ?_) _ _).seq ?_
  · obtain ⟨xs, ys, D'⟩ := acc
    refine ROk.seq ?_ fun _ => (coin_keyedIn G aes D K ctx hctx _).seq fun _ => rOk_pure _
    split_ifs
    · exact compareMult_keyedIn G aes D K ctx hctx _ _
    · exact extendMult_keyedIn G aes D K ctx hctx _
  intro p
  apply (rOk_foldlM _ (fun acc j => (extendMult_keyedIn G aes D K ctx hctx _).seq fun _ =>
    (coin_keyedIn G aes D K ctx hctx _).seq fun _ => rOk_pure _) _ _).seq
  intro p'
  exact (randElements_keyedIn G aes D K ctx hctx _).seq fun _ =>
    (extendMult_keyedIn G aes D K ctx hctx _).seq fun _ =>
      (coin_keyedIn G aes D K ctx hctx _).seq fun _ =>
        (rOk_lift (pOk_require _)).seq fun _ =>
          (rOk_lift (openSh_ok _ K ctx _ _)).seq fun _ =>
            rOk_lift (pOk_require _)

end Blocks

/-! ## The instructions -/

section Instrs

variable [Field E] [Algebra Bit E] (K : Constants C E) (mode : ReshareMode) (em : Option (Emulation C))

/-- A lane input off each keyed cell. -/
def LanesUnkeyed (input : Array UInt64) : Prop :=
  ¬ KeyedCellInput (C := C) (keyCell (C := C)) (lanesBytes input)

/-- The operator's PRSS keys and the seeds of its terms satisfy the key predicate. -/
def CtxIn (ctx : Context C) : Prop :=
  CtxOk (fun _ k => G k) ctx ∧ ∀ T, ctx.self ∈ C.holders T → G (ctx.keys.seed T)

/-- An operator whose keys all have `G` has `CtxIn`. -/
theorem ctxIn_contextOf (i : C.Party) (keys : Tsig.Keys C) (hseed : ∀ T, G (keys.seed T))
    (hpair : ∀ j, G (keys.pairKey j)) : CtxIn G (contextOf i keys) :=
  ⟨⟨fun T _ => hseed T, fun j _ => hpair j⟩, fun T _ => hseed T⟩

/-- Instruction `i` from a state whose keys have `G` makes byte calls at keyed cells only under keys
of `G`, and keeps the context. -/
def InstrKeyedIn (i : Instr P) : Prop :=
  ∀ a : ExecState C P, CtxIn G a.ctx →
    Reach (PartyQuery C E (KeyedIn G)) (fun o => ∀ a', o = some a' → a'.ctx = a.ctx)
      ((Program.exec (hiddenHash (romHash C aes) D) K mode em [i]).runFrom a).run

private theorem InstrOk.keyedIn {i : Instr P} (h : InstrOk aes D (KeyedIn G) (fun _ k => G k) K mode em i) :
    InstrKeyedIn (E := E) G aes D K mode em i :=
  fun a ha => h a ha.1

private theorem input_keyedIn (block : Block) (select : P → ℕ) :
    InstrKeyedIn (E := E) G aes D K mode em (.input block select : Instr P) := by
  intro a ha
  rw [exec_input]
  refine reach_zeroRound _ _ ?_ fun r a' e => by
    cases e
    rfl
  unfold inputLocal
  refine reach_mapM _ (fun T => ?_) _
  split_ifs with hT
  · exact reach_flatMapM_loop _ (fun x => reach_map _
      (prf_keyedIn G aes D _ (ha.2 T hT) x) fun _ _ => trivial) _ []
  · exact reach_pure trivial

private theorem and_keyedIn : InstrOk aes D (KeyedIn G) (fun _ k => G k) K mode em (.and : Instr P) := by
  intro a ha
  by_cases hd : a.layer < depth a.circuits
  · cases mode
    · rw [exec_and_peer _ K em a hd]
      exact reach_oneRound _ _ _ (rerandDraws_keyedIn G aes D a.ctx ha _ _)
        (fun _ e => by cases e) fun rz inbox => reach_pure fun a' e => by
          cases e
          rfl
    · rw [exec_and_collector _ K em a hd]
      exact reach_twoRound _ _ _ _ (rerandDraws_keyedIn G aes D a.ctx ha _ _)
        (fun _ e => by cases e) fun m inbox2 => reach_pure fun a' e => by
          cases e
          rfl
  · rw [exec_and_skip _ K mode em a hd]
    exact reach_pure fun a' e => by
      cases e
      rfl

private theorem rerand_keyedIn : InstrOk aes D (KeyedIn G) (fun _ k => G k) K mode em (.rerand : Instr P) := by
  intro a ha
  rw [exec_rerand]
  exact reach_oneRound _ _ _ (rerandDraws_keyedIn G aes D a.ctx ha _ _) (fun _ e => by cases e)
    fun rz inbox => reach_pure fun a' e => by
      cases e
      rfl

private theorem check_keyedIn : InstrOk aes D (KeyedIn G) (fun _ k => G k) K mode em (.check : Instr P) := by
  intro a ha
  rw [exec_check, OptionT.run_map]
  exact reach_map _ (checkViews_keyedIn G aes D K a.ctx ha a.tuples a.run) fun o _ a' e => by
    rcases o with _ | p
    · cases e
    · cases e
      rfl

private theorem open_keyedIn (store : List (List Bit) → P → P) :
    InstrOk aes D (KeyedIn G) (fun _ k => G k) K mode em (.open store : Instr P) := by
  intro a _
  rw [exec_open']
  refine reach_oneRound _ _ _ ?_ (fun _ e => by cases e) fun _ inbox => ?_
  · unfold openLoc
    rw [openDigests_hiddenHash]
    refine reach_liftStreams_keyedIn G _ ?_
    unfold openDigests
    refine allQueries_mapM _ (fun T => ?_) _
    split_ifs
    · exact romHash_copy_keyed G aes _
    · exact allQueriesSatisfy_pure _ _
  · unfold openPost
    rw [openCheck_hiddenHash]
    refine reach_map _ (reach_liftStreams_keyedIn G _ ?_) fun d _ a' e => ?_
    · unfold openCheck
      refine allQueries_mapM _ (fun T => ?_) _
      split_ifs
      · exact allQueriesSatisfy_pure _ _
      · exact romHash_copy_keyed G aes _
    split_ifs at e
    cases e
    rfl

private theorem public_keyedIn (step : P → OracleComp PublicSpec (Option P))
    (h : (Instr.public step : Instr P).Admissible (LanesUnkeyed (C := C))) :
    InstrOk aes D (KeyedIn G) (fun _ k => G k) K mode em (.public step : Instr P) := by
  intro a _
  rw [exec_public]
  refine reach_zeroRound _ _ (reach_of_allQueries _ ?_) fun r a' e => ?_
  · refine AllQueriesSatisfy.mono (publicImpl_allQueries aes D _ (h.publicQueries a.pub)) fun t ht => ?_
    rcases t with n | b | x
    · exact ht.elim
    · obtain ⟨x, hx, rfl⟩ := ht
      exact keyedIn_of_not_keyed G hx
    · exact ht.elim
  · cases r with
    | none => cases e
    | some pub =>
      cases e
      rfl

/-- **Instruction key restriction**. Instructions use only keys satisfying `G` for keyed byte
calls if the initial keys satisfy `G` and public lane inputs avoid keyed cells. -/
theorem exec_keyedIn :
    ∀ (p : Program P), (∀ i ∈ p, i.Admissible (LanesUnkeyed (C := C))) → ∀ a : ExecState C P,
      CtxIn G a.ctx →
        Reach (PartyQuery C E (KeyedIn G)) (fun _ => True)
          ((Program.exec (hiddenHash (romHash C aes) D) K mode em p).runFrom a).run
  | [], _, a, _ => by
    simp only [Program.exec, ExecM.runFrom, StateT.run_pure, map_pure]
    exact reach_pure trivial
  | i :: p, hp, a, ha => by
    have hi : InstrKeyedIn (E := E) G aes D K mode em i := by
      cases i with
      | input block select => exact input_keyedIn G aes D K mode em block select
      | and => exact (and_keyedIn G aes D K mode em).keyedIn
      | out => exact (out_ok aes D _ _ K mode em).keyedIn
      | rerand => exact (rerand_keyedIn G aes D K mode em).keyedIn
      | check => exact (check_keyedIn G aes D K mode em).keyedIn
      | «open» store => exact (open_keyedIn G aes D K mode em store).keyedIn
      | «public» step =>
        exact (public_keyedIn G aes D K mode em step (hp _ List.mem_cons_self)).keyedIn
    rw [runFrom_cons]
    exact reach_optionT_bind _ _ (hi a ha) trivial fun a' ha' =>
      exec_keyedIn p (fun i hi' => hp i (List.mem_cons_of_mem _ hi')) a' (ha' ▸ ha)

end Instrs

end ThresholdLeanXmss.Mpc
