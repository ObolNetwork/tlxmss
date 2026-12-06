module

public import ThresholdLeanXmssDkg.Proofs.Mpc.CopyQueries.CopyCount

/-!
# The instructions with no copy call

The instructions `input`, `and`, `rerand` and `check` of the real run call the hash only at PRF
inputs and at stream keys.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open EthLib.Base (listEquivByteArray)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

section Bytes

/-- A copy input carries the copy tag immediately after its length prefix. -/
private theorem copyCell_byte {b : HashInput} (h : CopyCell b) : b[8]? = some 99 := by
  obtain ⟨v, rfl⟩ := h
  change (Tsig.tag "thlxmss-copy" ++ bitsBytes v)[8]? = some 99
  rw [List.getElem?_append_left (by decide +kernel)]
  decide +kernel

private theorem not_copyCell_streamKey {C : Committee} (key : Seed) :
    ¬ CopyCell (setupBytes (C := C) (.streamKey key)) := fun h => by
  have e := copyCell_byte h
  change (Tsig.tag "rss-prss" ++ key.bytes.toList)[8]? = some 99 at e
  rw [List.getElem?_append_left (by decide +kernel)] at e
  exact absurd e (by decide +kernel)

private theorem not_copyCell_prfInput (seed : Seed) (x : Tsig.Point) :
    ¬ CopyCell (listEquivByteArray.symm (Tsig.prfInput seed x)) := fun h => by
  have e := copyCell_byte h
  change (Tsig.tag "thlxmss-prf" ++ seed.bytes.toList ++ x.encode.bytes.toList)[8]? = some 99 at e
  rw [List.append_assoc, List.getElem?_append_left (by decide +kernel)] at e
  exact absurd e (by decide +kernel)

end Bytes

section Leaves

variable {C : Committee}

/-- The calls of a computation on coins and the byte oracle at the cells of `Pd`. -/
def HashCounted (Pd : HashInput → Prop) : (unifSpec + HashSpec).Domain → Prop
  | .inr b => Pd b
  | .inl _ => False

/-- Lifting base queries into the stream world preserves the bound on counted hash inputs. -/
theorem liftStreams_bound {Pd : HashInput → Prop} {α : Type} {oa : OracleComp (unifSpec + HashSpec) α}
    {n : ℕ} (h : IsQueryBoundP oa (HashCounted Pd) n) :
    IsQueryBoundP (Dkg.liftStreams (C := C) oa) (WorldCounted (hs := HashSpec) (C := C) Pd) n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure a => exact isQueryBoundP_pure _ _ _
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    unfold Dkg.liftStreams
    rw [simulateQ_query_bind]
    rcases t with m | b
    · change IsQueryBoundP (liftM (OracleSpec.query (spec := unifSpec + StreamWorld HashSpec C) (.inl m)) >>=
        fun u => Dkg.liftStreams (C := C) (k u)) _ n
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨h.1, fun u => ih u (h.2 u)⟩
    · change IsQueryBoundP (liftM (OracleSpec.query (spec := unifSpec + StreamWorld HashSpec C) (.inr (.inl b)))
        >>= fun u => Dkg.liftStreams (C := C) (k u)) _ n
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨h.1, fun u => ih u (h.2 u)⟩

/-- A predicate on hash inputs that holds at no stream key and at no PRF input. -/
def KeyPrfFree (C : Committee) (Pd : HashInput → Prop) : Prop :=
  (∀ key : Seed, ¬ Pd (setupBytes (C := C) (.streamKey key))) ∧
    ∀ (seed : Seed) (x : Tsig.Point), ¬ Pd (listEquivByteArray.symm (Tsig.prfInput seed x))

/-- Stream keys and PRF inputs never encode a copy query. -/
theorem keyPrfFree_copyCell : KeyPrfFree C CopyCell :=
  ⟨not_copyCell_streamKey, not_copyCell_prfInput⟩

private theorem stream_copyFree (aes : Aes) (D : Coalition C) {Pd : HashInput → Prop} (free : KeyPrfFree C Pd)
    (name : KeyName C) (key : Seed) (ρ idx position : ℕ) :
    IsQueryBoundP ((hiddenHash (romHash C aes) D).stream name key ρ idx position)
      (WorldCounted (hs := HashSpec) (C := C) Pd) 0 := by
  unfold hiddenHash
  dsimp only
  split_ifs
  · exact (isQueryBoundP_query_iff _ _ 0).2 fun h => (h : False).elim
  · refine liftStreams_bound ?_
    rw [romHash_stream_eq]
    exact isQueryBoundP_map_of _
      ((isQueryBoundP_query_iff _ _ 0).2 fun h => absurd h (free.1 key))

/-- If the counted region excludes PRF inputs and stream keys, a hidden-hash PRF call spends no
counted query. -/
theorem prf_copyFree (aes : Aes) (D : Coalition C) {Pd : HashInput → Prop} (free : KeyPrfFree C Pd)
    (seed : Seed) (x : Tsig.Point) :
    IsQueryBoundP ((hiddenHash (romHash C aes) D).prf seed x)
      (WorldCounted (hs := HashSpec) (C := C) Pd) 0 := by
  refine liftStreams_bound ?_
  rw [romHash_prf_eq]
  exact isQueryBoundP_map_of _
    ((isQueryBoundP_query_iff _ _ 0).2 fun h => absurd h (free.2 seed x))

/-- A list traversal spends no counted queries if none of its steps does. -/
theorem isQueryBoundP_mapM_zero {κ α β : Type} {spec : OracleSpec κ} {p : κ → Prop}
    (f : α → OracleComp spec β) (hf : ∀ a, IsQueryBoundP (f a) p 0) :
    ∀ l : List α, IsQueryBoundP (l.mapM f) p 0
  | [] => isQueryBoundP_pure _ _ _
  | a :: l => by
    rw [List.mapM_cons]
    exact (isQueryBoundP_bind (hf a) fun _ _ =>
      isQueryBoundP_bind (isQueryBoundP_mapM_zero f hf l) fun _ _ =>
        isQueryBoundP_pure _ _ 0).mono (by omega)

private theorem isQueryBoundP_flatMapM_zero {κ α β : Type} {spec : OracleSpec κ} {p : κ → Prop}
    (f : α → OracleComp spec (List β)) (hf : ∀ a, IsQueryBoundP (f a) p 0) :
    ∀ l : List α, IsQueryBoundP (l.flatMapM f) p 0
  | [] => isQueryBoundP_pure _ _ _
  | a :: l => by
    rw [List.flatMapM_cons]
    exact (isQueryBoundP_bind (hf a) fun _ _ =>
      isQueryBoundP_bind (isQueryBoundP_flatMapM_zero f hf l) fun _ _ =>
        isQueryBoundP_pure _ _ 0).mono (by omega)

end Leaves

section Blocks

variable {C : Committee} {E : Type} [Field E] [Algebra Bit E] (K : Constants C E) (aes : Aes)
  (D : Coalition C) (ctx : Context C) {Pd : HashInput → Prop}

omit [Field E] [Algebra Bit E] in
/-- Sequencing executor steps that avoid the counted inputs also avoids those inputs. -/
theorem execBound_bind0 {σ α β : Type}
    {x : StateT σ (PartyM (StreamWorld HashSpec C) C E RealSpec) α}
    {f : α → StateT σ (PartyM (StreamWorld HashSpec C) C E RealSpec) β}
    (hx : ExecBound Pd x 0) (hf : ∀ a, ExecBound Pd (f a) 0) :
    ExecBound Pd (x >>= f) 0 :=
  execBound_bind hx hf

omit [Field E] [Algebra Bit E] in
private theorem execBound_modifyGet {σ α : Type} (f : σ → α × σ) :
    ExecBound Pd (modifyGet f : StateT σ (PartyM (StreamWorld HashSpec C) C E RealSpec) α) 0 :=
  fun _ => isQueryBoundP_pure _ _ _

/-- One step of the walk of a computation with no copy call. -/
macro "free_step" : tactic => `(tactic| first
  | exact execBound_pure _
  | exact execBound_get
  | exact execBound_set _
  | exact execBound_failure
  | exact execBound_modify _
  | exact execBound_modifyGet _
  | exact exchange_bound _
  | exact require_bound _
  | exact isQueryBoundP_pure _ _ _
  | refine execBound_bind0 ?_ fun _ => ?_
  | refine execBound_lift ?_
  | refine optionT_bind_bound (n := 0) (m := 0) ?_ (fun _ => ?_) le_rfl
  | dsimp only
  | split)

private theorem prgBits_copyFree (free : KeyPrfFree C Pd) (name : KeyName C) (key : Seed) (ρ idx count : ℕ) :
    IsQueryBoundP (prgBits (hiddenHash (romHash C aes) D) name key ρ idx count)
      (WorldCounted (hs := HashSpec) (C := C) Pd) 0 := by
  unfold prgBits
  exact (isQueryBoundP_bind (isQueryBoundP_mapM_zero _ (fun _ => stream_copyFree aes D free _ _ _ _ _) _)
    fun _ _ => isQueryBoundP_pure _ _ 0).mono le_rfl

/-- A codec whose draws call no copy hash. -/
def CodecFree (Pd : HashInput → Prop) {R : Type} (codec : Codec (StreamWorld HashSpec C) C E R) : Prop :=
  ∀ name key ρ idx count, IsQueryBoundP (codec.draw name key ρ idx count)
    (WorldCounted (hs := HashSpec) (C := C) Pd) 0

omit [Field E] [Algebra Bit E] in
private theorem bitCodec_free (free : KeyPrfFree C Pd) :
    CodecFree Pd (bitCodec (E := E) (hiddenHash (romHash C aes) D)) :=
  prgBits_copyFree aes D free

private theorem elementCodec_free (free : KeyPrfFree C Pd) :
    CodecFree Pd (elementCodec (hiddenHash (romHash C aes) D) K) :=
  fun name key ρ idx _ =>
    (isQueryBoundP_bind (prgBits_copyFree aes D free name key ρ idx _) fun _ _ =>
      isQueryBoundP_pure _ _ 0).mono le_rfl

omit [Field E] [Algebra Bit E] in
/-- PRSS draws avoid the counted inputs if the codec's draws do. -/
theorem prssRandomness_copyFree {R : Type} [Zero R] (codec : Codec (StreamWorld HashSpec C) C E R)
    (free : CodecFree Pd codec) (idx count : ℕ) :
    ExecBound Pd (prssRandomness (G := RealSpec) ctx codec idx count) 0 := by
  unfold prssRandomness freshLabel
  refine execBound_bind0 (execBound_modifyGet _) fun ρ => ?_
  refine execBound_bind0 (execBound_lift (localStep_bound (isQueryBoundP_mapM_zero _ (fun T => ?_) _)))
    fun _ => ?_
  · split
    · exact free _ _ _ _ _
    · exact isQueryBoundP_pure _ _ _
  refine execBound_bind0 (execBound_lift (localStep_bound (isQueryBoundP_mapM_zero _ (fun j => ?_) _)))
    fun _ => execBound_pure _
  split
  · exact isQueryBoundP_pure _ _ _
  · exact free _ _ _ _ _

/-- Opening Shamir shares makes no counted hash query. -/
theorem openSh_copyFree (v : ℕ → E) (count : ℕ) :
    IsQueryBoundP (openSh (hs := StreamWorld HashSpec C) (G := RealSpec) K ctx v count).run
      (PartyCounted (hs := HashSpec) (C := C) (E := E) Pd) 0 := by
  unfold openSh
  repeat free_step

/-- Resharing with supplied randomness makes no counted hash query. -/
theorem reshare_copyFree {R : Type} [Field R] (codec : Codec (StreamWorld HashSpec C) C E R)
    (randomness : PrssOutput C R) (v : ℕ → R) (count : ℕ) :
    ExecBound Pd (reshare (G := RealSpec) K ctx codec randomness v count) 0 := by
  obtain ⟨r, Z⟩ := randomness
  unfold reshare record
  repeat free_step

private theorem reshareCollector_copyFree (randomness : PrssOutput C Bit) (v : ℕ → Bit) (count : ℕ) :
    ExecBound Pd (reshareCollector (G := RealSpec) (hiddenHash (romHash C aes) D) K ctx
      randomness v count) 0 := by
  obtain ⟨r, Z⟩ := randomness
  unfold reshareCollector record
  repeat free_step

/-- Both reshare modes avoid counted hash queries when they use supplied randomness. -/
theorem reshareWith_copyFree (mode : ReshareMode) (randomness : PrssOutput C Bit) (v : ℕ → Bit)
    (count : ℕ) :
    ExecBound Pd (reshareWith (G := RealSpec) (hiddenHash (romHash C aes) D) K ctx mode
      randomness v count) 0 := by
  cases mode
  · exact reshare_copyFree K ctx _ _ _ _
  · exact reshareCollector_copyFree K aes D ctx _ _ _

omit [Field E] [Algebra Bit E] in
/-- A fold of executor steps avoids the counted inputs if every step does. -/
theorem execBound_foldlM0 {σ α β : Type}
    (f : α → β → StateT σ (PartyM (StreamWorld HashSpec C) C E RealSpec) α)
    (hf : ∀ a b, ExecBound Pd (f a b) 0) :
    ∀ (l : List β) (init : α), ExecBound Pd (l.foldlM f init) 0
  | [], init => execBound_pure init
  | b :: l, init => by
    rw [List.foldlM_cons]
    exact execBound_bind0 (hf init b) fun a => execBound_foldlM0 f hf l a

/-- Adding messages to a reshare with supplied randomness costs no counted hash query. -/
theorem reshareExtra_copyFree {R : Type} [Field R] (codec : Codec (StreamWorld HashSpec C) C E R)
    (randomness : PrssOutput C R) (v : ℕ → R) (count : ℕ) (extra : Mail C E) :
    ExecBound Pd (reshareExtra (G := RealSpec) K ctx codec randomness v count extra) 0 := by
  obtain ⟨r, Z⟩ := randomness
  unfold reshareExtra record
  repeat free_step

private theorem compareMult_copyFree (free : CodecFree Pd (elementCodec (hiddenHash (romHash C aes) D) K)) {d : ℕ} (r : Fin d → E)
    (products : List (Product C E)) :
    ExecBound Pd (compareMult (hiddenHash (romHash C aes) D) K ctx r products) 0 := by
  unfold compareMult
  refine execBound_bind0 execBound_get fun _ => ?_
  refine execBound_bind0 (prssRandomness_copyFree ctx _ free 0 _)
    fun _ => ?_
  refine execBound_bind0 (reshareExtra_copyFree K ctx _ _ _ _ _) fun _ => ?_
  exact execBound_bind0 (execBound_lift (require_bound _)) fun _ => execBound_pure _

private theorem sliceReshare_copyFree (free : CodecFree Pd (elementCodec (hiddenHash (romHash C aes) D) K))
    (buildingBlocks : CheckBuildingBlocks (StreamWorld HashSpec C) C E RealSpec)
    (hext : ∀ ps, ExecBound Pd (buildingBlocks.extendMult ps) 0) {d : ℕ} (r : Fin d → E) (j : ℕ)
    (products : List (Product C E)) :
    ExecBound Pd (if j = 0 then compareMult (hiddenHash (romHash C aes) D) K ctx r products
      else buildingBlocks.extendMult products) 0 := by
  split
  · exact compareMult_copyFree K aes D ctx free r products
  · exact hext products

private theorem checkViews_copyFree (free : CodecFree Pd (elementCodec (hiddenHash (romHash C aes) D) K))
    (buildingBlocks : CheckBuildingBlocks (StreamWorld HashSpec C) C E RealSpec)
    (hcoin : ∀ n, ExecBound Pd (buildingBlocks.coin n) 0)
    (hext : ∀ ps, ExecBound Pd (buildingBlocks.extendMult ps) 0)
    (hrand : ∀ n, ExecBound Pd (buildingBlocks.randElements n) 0) (tuples : List (Tuple C)) :
    ExecBound Pd (checkViews (hiddenHash (romHash C aes) D) K ctx buildingBlocks tuples) 0 := by
  unfold checkViews
  dsimp only
  split
  · exact execBound_pure _
  refine execBound_bind0 (hcoin _) fun τ => ?_
  refine execBound_bind0 (execBound_lift (require_bound _)) fun _ => ?_
  refine execBound_bind0 (execBound_foldlM0 _ (fun acc j => ?_) _ _) fun acc => ?_
  · obtain ⟨xs, ys, claim⟩ := acc
    refine execBound_bind0 (sliceReshare_copyFree K aes D ctx free buildingBlocks hext _ _ _)
      fun _ => ?_
    exact execBound_bind0 (hcoin 1) fun _ => execBound_pure _
  obtain ⟨xs, ys, claim⟩ := acc
  refine execBound_bind0 (execBound_foldlM0 _ (fun acc j => ?_) _ _) fun acc => ?_
  · obtain ⟨A, B, claim'⟩ := acc
    refine execBound_bind0 (hext _) fun _ => ?_
    exact execBound_bind0 (hcoin 1) fun _ => execBound_pure _
  obtain ⟨A, B, claim'⟩ := acc
  refine execBound_bind0 (hrand 2) fun _ => ?_
  refine execBound_bind0 (hext _) fun _ => ?_
  refine execBound_bind0 (hcoin 1) fun _ => ?_
  refine execBound_bind0 (execBound_lift (require_bound _)) fun _ => ?_
  refine execBound_bind0 (execBound_lift (openSh_copyFree K ctx _ _)) fun _ => ?_
  exact execBound_lift (require_bound _)

private theorem realCheckBuildingBlocks_coin (free : CodecFree Pd (elementCodec (hiddenHash (romHash C aes) D) K)) (count : ℕ) :
    ExecBound Pd ((realCheckBuildingBlocks (G := RealSpec) (hiddenHash (romHash C aes) D) K
      ctx).coin count) 0 := by
  unfold realCheckBuildingBlocks coinWith
  dsimp only
  refine execBound_bind0 (prssRandomness_copyFree ctx _ free 1 count)
    fun _ => ?_
  exact execBound_bind0 (execBound_lift (openSh_copyFree K ctx _ _)) fun _ => execBound_pure _

private theorem realCheckBuildingBlocks_extendMult (free : CodecFree Pd (elementCodec (hiddenHash (romHash C aes) D) K))
    (products : List (Product C E)) :
    ExecBound Pd ((realCheckBuildingBlocks (G := RealSpec) (hiddenHash (romHash C aes) D) K
      ctx).extendMult products) 0 := by
  unfold realCheckBuildingBlocks
  dsimp only
  exact execBound_bind0 (prssRandomness_copyFree ctx _ free 0 _)
    fun _ => reshare_copyFree K ctx _ _ _ _

private theorem realCheckBuildingBlocks_randElements (free : CodecFree Pd (elementCodec (hiddenHash (romHash C aes) D) K)) (count : ℕ) :
    ExecBound Pd ((realCheckBuildingBlocks (G := RealSpec) (hiddenHash (romHash C aes) D) K
      ctx).randElements count) 0 := by
  unfold realCheckBuildingBlocks
  exact prssRandomness_copyFree ctx _ free 1 count

omit [Field E] [Algebra Bit E] in
private theorem inputShares_copyFree (free : KeyPrfFree C Pd) (job : Job) :
    IsQueryBoundP (inputShares (G := RealSpec) (E := E) (hiddenHash (romHash C aes) D) ctx job).run
      (PartyCounted (hs := HashSpec) (C := C) (E := E) Pd) 0 := by
  unfold inputShares
  refine optionT_bind_bound (n := 0) (m := 0) (localStep_bound (isQueryBoundP_mapM_zero _
    (fun T => ?_) _)) (fun _ => isQueryBoundP_pure _ _ _) le_rfl
  split
  · exact isQueryBoundP_flatMapM_zero _ (fun x => isQueryBoundP_map_of _ (prf_copyFree aes D free _ x)) _
  · exact isQueryBoundP_pure _ _ _

variable {P : Type} (mode : ReshareMode)

private theorem input_copyFree (free : KeyPrfFree C Pd) (block : Block) (select : P → ℕ) :
    ExecBound Pd ((Instr.input block select : Instr P).exec (hiddenHash (romHash C aes) D) K
      mode none) 0 := by
  simp only [Instr.exec]
  exact execBound_bind0 execBound_get fun s => execBound_bind0 (execBound_party
    (inputShares_copyFree aes D _ free _)) fun _ => execBound_set _

/-- An AND layer avoids counted queries when its bit codec does. -/
theorem and_copyFree (free : CodecFree Pd (bitCodec (E := E) (hiddenHash (romHash C aes) D))) :
    ExecBound Pd ((Instr.and : Instr P).exec (hiddenHash (romHash C aes) D) K mode none) 0 := by
  simp only [Instr.exec]
  repeat (first
    | refine execBound_party ?_
    | exact (execBound_bind0 (prssRandomness_copyFree _ _ free 0 _)
        fun _ => reshareWith_copyFree K aes D _ mode _ _ _) _
    | free_step)

/-- Rerandomization avoids counted queries when its bit codec does. -/
theorem rerand_copyFree (free : CodecFree Pd (bitCodec (E := E) (hiddenHash (romHash C aes) D))) :
    ExecBound Pd ((Instr.rerand : Instr P).exec (hiddenHash (romHash C aes) D) K mode none)
      0 := by
  simp only [Instr.exec]
  repeat (first
    | refine execBound_party ?_
    | exact (execBound_bind0 (prssRandomness_copyFree _ _ free 0 _)
        fun _ => reshare_copyFree K _ _ _ _ _) _
    | free_step)

/-- The check avoids counted queries when its field codec does. -/
theorem check_copyFree (free : CodecFree Pd (elementCodec (hiddenHash (romHash C aes) D) K)) :
    ExecBound Pd ((Instr.check : Instr P).exec (hiddenHash (romHash C aes) D) K mode none)
      0 := by
  simp only [Instr.exec]
  repeat (first
    | refine execBound_party ?_
    | exact (checkViews_copyFree K aes D _ free _ (realCheckBuildingBlocks_coin K aes D _ free)
        (realCheckBuildingBlocks_extendMult K aes D _ free)
        (realCheckBuildingBlocks_randElements K aes D _ free) _) _
    | free_step)

/-- `input`, `and`, `rerand` and `check` call no input of `Pd`, when `Pd` holds at no stream
key and at no PRF input. -/
theorem freeSteps (free : KeyPrfFree C Pd) (D : Coalition C) :
    (∀ (block : Block) (select : P → ℕ), ExecBound Pd
      ((Instr.input block select : Instr P).exec (hiddenHash (romHash C aes) D) K mode none) 0) ∧
    ExecBound Pd ((Instr.and : Instr P).exec (hiddenHash (romHash C aes) D) K mode none) 0 ∧
    ExecBound Pd ((Instr.rerand : Instr P).exec (hiddenHash (romHash C aes) D) K mode none) 0 ∧
    ExecBound Pd ((Instr.check : Instr P).exec (hiddenHash (romHash C aes) D) K mode none) 0 :=
  ⟨input_copyFree K aes D mode free, and_copyFree K aes D mode (bitCodec_free aes D free),
    rerand_copyFree K aes D mode (bitCodec_free aes D free), check_copyFree K aes D mode (elementCodec_free K aes D free)⟩

/-- **No copy call** in `input`, `and`, `rerand` and `check`. -/
theorem copyFreeSteps : CopyFreeSteps K mode (P := P) aes :=
  freeSteps K aes mode keyPrfFree_copyCell

end Blocks

end ThresholdLeanXmss.Mpc
