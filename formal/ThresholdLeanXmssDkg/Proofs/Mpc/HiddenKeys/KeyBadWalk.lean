module

public import ThresholdLeanXmssDkg.Proofs.Mpc.HiddenKeys.KeyBadLinked
public import ThresholdLeanXmssDkg.Proofs.TreeGeneration.HashDomains

/-!
# Allowed queries in operator programs

The executor preserves a local query restriction when the keys and hash operations respect it
and public inputs avoid stream cells.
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

/-! ## The byte calls off the stream cells -/

/-- A coin, or a byte call off each stream cell. -/
def OffCells : (unifSpec + HashSpec).Domain → Prop
  | .inl _ => True
  | .inr x => ∀ k, x ≠ streamCell (C := C) k

/-- A setup input of another kind is no stream cell. The first byte of the tag separates them. -/
theorem setupBytes_ne_streamCell (q : SetupQuery C) (hq : ∀ k, q ≠ .streamKey k) (k : Seed) :
    setupBytes q ≠ streamCell (C := C) k := by
  obtain ⟨rest, hr⟩ := setupBytes_tag q
  obtain ⟨rest', hr'⟩ := setupBytes_tag (C := C) (.streamKey k)
  change setupBytes q ≠ setupBytes (.streamKey k)
  rw [hr, hr']
  cases q
  all_goals simp only [setupTagName]
  all_goals first
    | exact absurd rfl (hq _)
    | exact tag_append_ne (by decide) (by decide) (k := 0) (by decide) (by decide +kernel) _ _

/-- A predicate on every query also holds on every reachable query. -/
theorem reach_of_allQueries {κ : Type} {spec : OracleSpec κ} {Pq : κ → Prop} {α : Type}
    (oa : OracleComp spec α) (h : AllQueriesSatisfy oa Pq) : Reach Pq (fun _ => True) oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => trivial
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at h
    exact reach_query_bind t k h.1 fun u => ih u (h.2 u)

/-- A computation on the byte oracle off the stream cells makes calls with linked keys in the world
with the stream oracle. -/
private theorem allQueries_liftStreams_keyQuery (Hid : KeyName C → Prop) (val : KeyName C → Seed)
    {β : Type} (oa : OracleComp (unifSpec + HashSpec) β) (h : AllQueriesSatisfy oa (OffCells (C := C))) :
    AllQueriesSatisfy (Dkg.liftStreams (C := C) oa) (KeyQuery Hid val) := by
  exact Dkg.allQueries_liftStreams h (fun _ _ => trivial) (fun _ hx => hx)

/-- Lifting a computation whose byte queries avoid stream cells preserves the linked-key
restriction. -/
theorem reach_liftStreams_keyQuery (Hid : KeyName C → Prop) (val : KeyName C → Seed)
    {β : Type} (oa : OracleComp (unifSpec + HashSpec) β) (h : AllQueriesSatisfy oa (OffCells (C := C))) :
    Reach (KeyQuery Hid val) (fun _ => True) (Dkg.liftStreams (C := C) oa) :=
  reach_of_allQueries _ (allQueries_liftStreams_keyQuery Hid val oa h)

variable (aes : Aes)

/-- A setup hash of another kind than a stream key calls the byte oracle off the stream cells. -/
theorem romHash_setup_offCells (q : SetupQuery C) (oa : OracleComp (unifSpec + HashSpec) Seed)
    (h : setupCall (romHash C aes) q = some oa) : AllQueriesSatisfy oa (OffCells (C := C)) := by
  have hq : ∀ k, q ≠ .streamKey k := fun k e => by subst e; simp [setupCall] at h
  rw [romHash_setup_eq aes q oa h]
  exact allQueries_map _ ((allQueriesSatisfy_query_iff _ _).2 (setupBytes_ne_streamCell q hq))

/-- The PRF input encoding avoids stream cells on the byte oracle. -/
theorem romHash_prf_offCells (seed : Seed) (x : Tsig.Point) :
    AllQueriesSatisfy ((romHash C aes).prf seed x) (OffCells (C := C)) := by
  rw [romHash_prf_eq]
  exact allQueries_map _ ((allQueriesSatisfy_query_iff _ _).2 fun k => prfInput_ne_streamKeyInput seed x k)

private theorem romHash_copy_offCells (values : List Bit) :
    AllQueriesSatisfy ((romHash C aes).copy values) (OffCells (C := C)) :=
  romHash_setup_offCells aes (.copy values) _ rfl

/-! ## Programs of an operator whose calls have a property -/

section Generic

variable (Pl : (unifSpec + StreamWorld HashSpec C).Domain → Prop)

/-- The same for a step on the run state, from each run state. -/
def ROk {α : Type} (m : RunM (StreamWorld HashSpec C) C E RealSpec α) : Prop :=
  ∀ st, POk Pl (m.run st)

variable {Pl}

/-- Sequencing stateful operator programs preserves their common query restriction. -/
theorem ROk.seq {α β : Type} {x : RunM (StreamWorld HashSpec C) C E RealSpec α}
    {k : α → RunM (StreamWorld HashSpec C) C E RealSpec β} (hx : ROk Pl x)
    (hk : ∀ v, ROk Pl (k v)) : ROk Pl (x >>= k) := by
  intro st
  rw [POk, StateT.run_bind]
  exact reach_optionT_bind (Q := fun _ => True) _ _
    (reach_mono (fun _ h => h) (fun _ _ _ _ => trivial) _ (hx st)) trivial fun p _ => hk p.1 p.2

/-- Returning an executor result makes no local query. -/
theorem rOk_pure {α : Type} (v : α) :
    ROk (E := E) Pl (pure v : RunM (StreamWorld HashSpec C) C E RealSpec α) := fun st => by
  rw [POk, StateT.run_pure]
  exact reach_pure trivial

/-- Reading the run state makes no local query. -/
theorem rOk_get : ROk (E := E) Pl (get : RunM (StreamWorld HashSpec C) C E RealSpec (RunState C)) :=
  fun st => by
    rw [POk, StateT.run_get]
    exact reach_pure trivial

/-- Updating the run state makes no local query. -/
theorem rOk_modify (f : RunState C → RunState C) :
    ROk (E := E) Pl (modify f : RunM (StreamWorld HashSpec C) C E RealSpec PUnit) := fun st => by
  simp only [POk, modify, StateT.run_modifyGet]
  exact reach_pure trivial

/-- Lifting an operator step to the executor preserves its local query restriction. -/
theorem rOk_lift {α : Type} {y : PartyM (StreamWorld HashSpec C) C E RealSpec α} (hy : POk Pl y) :
    ROk Pl (StateT.lift y : RunM (StreamWorld HashSpec C) C E RealSpec α) := fun st => by
  rw [POk, StateT.run_lift]
  exact reach_optionT_bind (Q := fun _ => True) _ _
    (reach_mono (fun _ h => h) (fun _ _ _ _ => trivial) _ hy) trivial fun _ _ => reach_pure trivial

/-- A fold preserves the local query restriction shared by all of its steps. -/
theorem rOk_foldlM {α β : Type} (f : α → β → RunM (StreamWorld HashSpec C) C E RealSpec α)
    (h : ∀ acc b, ROk Pl (f acc b)) : ∀ (l : List β) (init : α), ROk Pl (l.foldlM f init)
  | [], init => by
    rw [List.foldlM_nil]
    exact rOk_pure init
  | b :: l, init => by
    rw [List.foldlM_cons]
    exact (h init b).seq fun acc => rOk_foldlM f h l acc

end Generic

/-! ## The draws with linked keys -/

section Draws

variable (D : Coalition C) (Pl : (unifSpec + StreamWorld HashSpec C).Domain → Prop)
  (Ok : KeyName C → Seed → Prop)

/-- The calls `Pl` allow each coin, each byte call off the stream cells, and each stream of the
hidden hash under a name and a key with `Ok`. -/
structure CallsOk : Prop where
  coin : ∀ n, Pl (.inl n)
  byte : ∀ x, (∀ k, x ≠ streamCell (C := C) k) → Pl (.inr (.inl x))
  draw : ∀ name key, Ok name key → ∀ ρ idx position,
    Reach Pl (fun _ => True) ((hiddenHash (romHash C aes) D).stream name key ρ idx position)

/-- The keys that an operator draws have `Ok`. -/
def CtxOk (ctx : Context C) : Prop :=
  (∀ T, ctx.self ∈ C.holders T → Ok (.term T) (ctx.prss.term T)) ∧
    ∀ j (h : ¬ j = ctx.self), Ok (.pair (C.pairOf ctx.self j (Ne.symm h))) (ctx.prss.pair j)

/-- The keys that an operator draws are hidden and linked to `val`. -/
abbrev CtxLinked (val : KeyName C → Seed) (ctx : Context C) : Prop :=
  CtxOk (fun n k => Hidden D n ∧ k = val n) ctx

/-- A codec whose draws under a name and a key with `Ok` make only calls with `Pl`. -/
def CodecOk {R : Type} (codec : Codec (StreamWorld HashSpec C) C E R) : Prop :=
  ∀ name key ρ idx count, Ok name key → Reach Pl (fun _ => True) (codec.draw name key ρ idx count)

/-- The calls with linked keys allow the streams of the hidden names under their keys. -/
theorem callsOk_keyQuery (val : KeyName C → Seed) :
    CallsOk aes D (KeyQuery (Hidden D) val) (fun n k => Hidden D n ∧ k = val n) := by
  refine ⟨fun _ => trivial, fun x hx => hx, fun name key ⟨hn, hk⟩ ρ idx position => ?_⟩
  show Reach _ _ (if Hidden D name then _ else _)
  split_ifs
  exact (reach_query_bind (spec := unifSpec + StreamWorld HashSpec C)
    (Pq := KeyQuery (Hidden D) val) (Q := fun _ => True)
    (.inr (.inr ((name, key), ρ, idx, position))) pure ⟨hn, hk⟩ fun _ => trivial : _)

variable (hok : CallsOk aes D Pl Ok)
include hok

/-- If byte calls avoid stream cells, lifting the computation preserves the allowed query
predicate for its coins and bytes. -/
theorem reach_liftStreams_ok {β : Type} (oa : OracleComp (unifSpec + HashSpec) β)
    (h : AllQueriesSatisfy oa (OffCells (C := C))) :
    Reach Pl (fun _ => True) (Dkg.liftStreams (C := C) oa) := by
  exact reach_of_allQueries _ (Dkg.allQueries_liftStreams h (fun n _ => hok.coin n) hok.byte)

private theorem reach_prgBits_ok (name : KeyName C) (key : Seed) (hn : Ok name key) (ρ idx count : ℕ) :
    Reach Pl (fun _ => True) (prgBits (hiddenHash (romHash C aes) D) name key ρ idx count) := by
  unfold prgBits
  exact reach_bind _ _ (reach_mapM _ (fun position => hok.draw name key hn ρ idx position) _)
    fun _ _ => reach_pure trivial

private theorem bitCodec_ok : CodecOk Pl Ok (bitCodec (E := E) (hiddenHash (romHash C aes) D)) :=
  fun name key ρ idx count hn => reach_prgBits_ok aes D Pl Ok hok name key hn ρ idx count

private theorem elementCodec_ok [Field E] [Algebra Bit E] (K : Constants C E) :
    CodecOk Pl Ok (elementCodec (hiddenHash (romHash C aes) D) K) :=
  fun name key ρ idx _ hn =>
    reach_bind _ _ (reach_prgBits_ok aes D Pl Ok hok name key hn ρ idx _) fun _ _ =>
      reach_pure trivial

omit hok in
/-- PRSS draws respect the query predicate if the context has allowed keys and the codec permits
their draws. -/
theorem prssRandomness_ok {R : Type} [Zero R] (ctx : Context C) (hctx : CtxOk Ok ctx)
    (codec : Codec (StreamWorld HashSpec C) C E R) (hc : CodecOk Pl Ok codec) (idx count : ℕ) :
    ROk Pl (prssRandomness (G := RealSpec) ctx codec idx count) := fun st => by
  unfold prssRandomness freshLabel
  simp only [POk, StateT.run_bind, StateT.run_modifyGet, StateT.run_lift, StateT.run_pure, pure_bind,
    bind_assoc]
  refine reach_localStep_bind _ _ (reach_mapM _ (fun T => ?_) _) fun _ _ =>
    reach_localStep_bind _ _ (reach_mapM _ (fun j => ?_) _) fun _ _ => reach_pure trivial
  · split_ifs with hT
    · exact hc _ _ _ _ _ (hctx.1 T hT)
    · exact reach_pure trivial
  · split_ifs with hj
    · exact reach_pure trivial
    · exact hc _ _ _ _ _ (hctx.2 j hj)

private theorem rerandDraws_ok (ctx : Context C) (hctx : CtxOk Ok ctx) (ρ count : ℕ) :
    Reach Pl (fun _ => True) (rerandDraws (E := E) (hiddenHash (romHash C aes) D) ctx ρ count) := by
  unfold rerandDraws
  refine reach_bind _ _ (reach_mapM _ (fun T => ?_) _) fun _ _ =>
    reach_bind _ _ (reach_mapM _ (fun j => ?_) _) fun _ _ => reach_pure trivial
  · split_ifs with hT
    · exact bitCodec_ok aes D Pl Ok hok _ _ _ _ _ (hctx.1 T hT)
    · exact reach_pure trivial
  · split_ifs with hj
    · exact reach_pure trivial
    · exact bitCodec_ok aes D Pl Ok hok _ _ _ _ _ (hctx.2 j hj)

end Draws

/-! ## The building blocks of `check` -/

section Blocks

variable (D : Coalition C) (Pl : (unifSpec + StreamWorld HashSpec C).Domain → Prop)
  (Ok : KeyName C → Seed → Prop) (hok : CallsOk aes D Pl Ok) [Field E] [Algebra Bit E]
  (K : Constants C E) (ctx : Context C) (hctx : CtxOk Ok ctx)

/-- Opening Shamir shares respects any local query predicate. -/
theorem openSh_ok (v : ℕ → E) (count : ℕ) :
    POk Pl (openSh (hs := StreamWorld HashSpec C) (G := RealSpec) K ctx v count) := by
  unfold openSh
  dsimp only
  exact pOk_exchange_bind _ fun _ => (pOk_require _).bind fun _ => pOk_pure _

include hok hctx

private theorem coin_ok (count : ℕ) :
    ROk Pl ((realCheckBuildingBlocks (G := RealSpec) (hiddenHash (romHash C aes) D) K ctx).coin
      count) := by
  dsimp only [realCheckBuildingBlocks]
  refine (prssRandomness_ok Pl Ok ctx hctx _ (elementCodec_ok aes D Pl Ok hok K) 1 count).seq
    fun r => ?_
  unfold coinWith
  exact (rOk_lift (openSh_ok Pl K ctx _ _)).seq fun _ => rOk_pure _

private theorem extendMult_ok (products : List (Product C E)) :
    ROk Pl ((realCheckBuildingBlocks (G := RealSpec) (hiddenHash (romHash C aes) D) K ctx).extendMult
        products) := by
  dsimp only [realCheckBuildingBlocks]
  refine (prssRandomness_ok Pl Ok ctx hctx _ (elementCodec_ok aes D Pl Ok hok K) 0 _).seq
    fun r => ?_
  rcases r with ⟨r, Z⟩
  unfold reshare record
  exact (rOk_lift (pOk_exchange _)).seq fun _ => (rOk_modify _).seq fun _ => rOk_pure _

private theorem randElements_ok (count : ℕ) :
    ROk Pl ((realCheckBuildingBlocks (G := RealSpec) (hiddenHash (romHash C aes) D) K ctx).randElements
        count) := by
  dsimp only [realCheckBuildingBlocks]
  exact prssRandomness_ok Pl Ok ctx hctx _ (elementCodec_ok aes D Pl Ok hok K) 1 count

private theorem compareMult_ok {d : ℕ} (r : Fin d → E) (products : List (Product C E)) :
    ROk Pl (compareMult (hiddenHash (romHash C aes) D) K ctx r products) := by
  unfold compareMult
  refine rOk_get.seq fun _ =>
    (prssRandomness_ok Pl Ok ctx hctx _ (elementCodec_ok aes D Pl Ok hok K) 0 _).seq fun r => ?_
  rcases r with ⟨r, Z⟩
  unfold reshareExtra record
  exact (((rOk_lift (pOk_exchange _)).seq fun _ => (rOk_modify _).seq fun _ => rOk_pure _).seq
    fun _ => (rOk_lift (pOk_require _)).seq fun _ => rOk_pure _)

private theorem checkViews_ok (tuples : List (Tuple C)) :
    ROk Pl (checkViews (hiddenHash (romHash C aes) D) K ctx
        (realCheckBuildingBlocks (hiddenHash (romHash C aes) D) K ctx) tuples) := by
  unfold checkViews
  dsimp only
  split_ifs
  · exact rOk_pure _
  apply (coin_ok aes D Pl Ok hok K ctx hctx _).seq
  intro τ
  apply (rOk_lift (pOk_require _)).seq
  intro _
  refine (rOk_foldlM _ (fun acc j => ?_) _ _).seq ?_
  · obtain ⟨xs, ys, D'⟩ := acc
    refine ROk.seq ?_ fun _ => (coin_ok aes D Pl Ok hok K ctx hctx _).seq fun _ => rOk_pure _
    split_ifs
    · exact compareMult_ok aes D Pl Ok hok K ctx hctx _ _
    · exact extendMult_ok aes D Pl Ok hok K ctx hctx _
  intro p
  apply (rOk_foldlM _ (fun acc j => (extendMult_ok aes D Pl Ok hok K ctx hctx _).seq fun _ =>
    (coin_ok aes D Pl Ok hok K ctx hctx _).seq fun _ => rOk_pure _) _ _).seq
  intro p'
  exact (randElements_ok aes D Pl Ok hok K ctx hctx _).seq fun _ =>
    (extendMult_ok aes D Pl Ok hok K ctx hctx _).seq fun _ =>
      (coin_ok aes D Pl Ok hok K ctx hctx _).seq fun _ =>
        (rOk_lift (pOk_require _)).seq fun _ =>
          (rOk_lift (openSh_ok Pl K ctx _ _)).seq fun _ =>
            rOk_lift (pOk_require _)

end Blocks

/-! ## The instructions -/

section Instrs

variable (D : Coalition C) (Pl : (unifSpec + StreamWorld HashSpec C).Domain → Prop)
  (Ok : KeyName C → Seed → Prop) (hok : CallsOk aes D Pl Ok) [Field E] [Algebra Bit E]
  (K : Constants C E) (mode : ReshareMode) (em : Option (Emulation C))

/-- A lane input off each stream cell. -/
def LanesOff (input : Array UInt64) : Prop := ∀ k, lanesBytes input ≠ streamCell (C := C) k

/-- Instruction `i` from a state whose keys have `Ok` makes only calls with `Pl`, and keeps the
context. -/
def InstrOk (i : Instr P) : Prop :=
  ∀ a : ExecState C P, CtxOk Ok a.ctx →
    Reach (PartyQuery C E Pl) (fun o => ∀ a', o = some a' → a'.ctx = a.ctx)
      ((Program.exec (hiddenHash (romHash C aes) D) K mode em [i]).runFrom a).run

include hok

private theorem inputLocal_ok (block : Block) (a : ExecState C P) :
    Reach Pl (fun _ => True) (inputLocal (hiddenHash (romHash C aes) D) block a) := by
  unfold inputLocal
  refine reach_mapM _ (fun T => ?_) _
  split_ifs
  · exact reach_flatMapM_loop _ (fun x => reach_map _
      (reach_liftStreams_ok aes D Pl Ok hok _ (romHash_prf_offCells aes _ _)) fun _ _ => trivial) _ []
  · exact reach_pure trivial

private theorem input_ok (block : Block) (select : P → ℕ) :
    InstrOk aes D Pl Ok K mode em (.input block select : Instr P) := by
  intro a _
  rw [exec_input]
  exact reach_zeroRound _ _ (inputLocal_ok aes D Pl Ok hok block a) fun r a' e => by
    cases e
    rfl

private theorem and_ok : InstrOk aes D Pl Ok K mode em (.and : Instr P) := by
  intro a ha
  by_cases hd : a.layer < depth a.circuits
  · cases mode
    · rw [exec_and_peer _ K em a hd]
      exact reach_oneRound _ _ _ (rerandDraws_ok aes D Pl Ok hok a.ctx ha _ _)
        (fun _ e => by cases e) fun rz inbox => reach_pure fun a' e => by
          cases e
          rfl
    · rw [exec_and_collector _ K em a hd]
      exact reach_twoRound _ _ _ _ (rerandDraws_ok aes D Pl Ok hok a.ctx ha _ _)
        (fun _ e => by cases e) fun m inbox2 => reach_pure fun a' e => by
          cases e
          rfl
  · rw [exec_and_skip _ K mode em a hd]
    exact reach_pure fun a' e => by
      cases e
      rfl

omit hok in
/-- The output instruction respects the query restriction without using the hash. -/
theorem out_ok : InstrOk aes D Pl Ok K mode em (.out : Instr P) := by
  intro a _
  rw [exec_out]
  exact reach_pure fun a' e => by
    cases e
    rfl

private theorem rerand_ok : InstrOk aes D Pl Ok K mode em (.rerand : Instr P) := by
  intro a ha
  rw [exec_rerand]
  exact reach_oneRound _ _ _ (rerandDraws_ok aes D Pl Ok hok a.ctx ha _ _) (fun _ e => by cases e)
    fun rz inbox => reach_pure fun a' e => by
      cases e
      rfl

private theorem check_ok : InstrOk aes D Pl Ok K mode em (.check : Instr P) := by
  intro a ha
  rw [exec_check, OptionT.run_map]
  exact reach_map _ (checkViews_ok aes D Pl Ok hok K a.ctx ha a.tuples a.run) fun o _ a' e => by
    rcases o with _ | p
    · cases e
    · cases e
      rfl

omit hok in
private theorem openDigests_offCells (i : C.Party) (v : Shares C Bit) (count : ℕ) :
    AllQueriesSatisfy (openDigests (romHash C aes) K i v count) (OffCells (C := C)) := by
  unfold openDigests
  refine allQueries_mapM _ (fun T => ?_) _
  split_ifs
  · exact romHash_copy_offCells aes _
  · exact allQueriesSatisfy_pure _ _

omit hok in
private theorem openCheck_offCells (i : C.Party) (copy : Shares C Bit) (count : ℕ) :
    AllQueriesSatisfy (openCheck (romHash C aes) i copy count) (OffCells (C := C)) := by
  unfold openCheck
  refine allQueries_mapM _ (fun T => ?_) _
  split_ifs
  · exact allQueriesSatisfy_pure _ _
  · exact romHash_copy_offCells aes _

private theorem open_ok (store : List (List Bit) → P → P) :
    InstrOk aes D Pl Ok K mode em (.open store : Instr P) := by
  intro a _
  rw [exec_open']
  refine reach_oneRound _ _ _ ?_ (fun _ e => by cases e) fun _ inbox => ?_
  · unfold openLoc
    rw [openDigests_hiddenHash]
    exact reach_liftStreams_ok aes D Pl Ok hok _ (openDigests_offCells aes K _ _ _)
  · unfold openPost
    rw [openCheck_hiddenHash]
    refine reach_map _ (reach_liftStreams_ok aes D Pl Ok hok _ (openCheck_offCells aes _ _ _))
      fun d _ a' e => ?_
    split_ifs at e
    cases e
    rfl

private theorem public_ok (step : P → OracleComp PublicSpec (Option P))
    (h : (Instr.public step : Instr P).Admissible (LanesOff (C := C))) :
    InstrOk aes D Pl Ok K mode em (.public step : Instr P) := by
  intro a _
  rw [exec_public]
  refine reach_zeroRound _ _ (reach_of_allQueries _ ?_) fun r a' e => ?_
  · refine AllQueriesSatisfy.mono (publicImpl_allQueries aes D _ (h.publicQueries a.pub)) fun t ht => ?_
    rcases t with n | b | x
    · exact ht.elim
    · obtain ⟨x, hx, rfl⟩ := ht
      exact hok.byte _ hx
    · exact ht.elim
  · cases r with
    | none => cases e
    | some pub =>
      cases e
      rfl

/-- From a state with allowed keys, the executor makes only allowed local queries if public lane
inputs avoid stream cells and its hash calls respect the key restriction. -/
theorem exec_ok :
    ∀ (p : Program P), (∀ i ∈ p, i.Admissible (LanesOff (C := C))) → ∀ a : ExecState C P,
      CtxOk Ok a.ctx →
        Reach (PartyQuery C E Pl) (fun _ => True)
          ((Program.exec (hiddenHash (romHash C aes) D) K mode em p).runFrom a).run
  | [], _, a, _ => by
    simp only [Program.exec, ExecM.runFrom, StateT.run_pure, map_pure]
    exact reach_pure trivial
  | i :: p, hp, a, ha => by
    have hi : InstrOk aes D Pl Ok K mode em i := by
      cases i with
      | input block select => exact input_ok aes D Pl Ok hok K mode em block select
      | and => exact and_ok aes D Pl Ok hok K mode em
      | out => exact out_ok aes D Pl Ok K mode em
      | rerand => exact rerand_ok aes D Pl Ok hok K mode em
      | check => exact check_ok aes D Pl Ok hok K mode em
      | «open» store => exact open_ok aes D Pl Ok hok K mode em store
      | «public» step => exact public_ok aes D Pl Ok hok K mode em step (hp _ List.mem_cons_self)
    rw [runFrom_cons]
    exact reach_optionT_bind _ _ (hi a ha) trivial fun a' ha' =>
      exec_ok p (fun i hi' => hp i (List.mem_cons_of_mem _ hi')) a' (ha' ▸ ha)

end Instrs

end ThresholdLeanXmss.Mpc
