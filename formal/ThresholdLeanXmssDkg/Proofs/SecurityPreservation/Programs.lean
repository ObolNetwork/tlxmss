module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.ReductionCost
public import ThresholdLeanXmssDkg.Proofs.Dealer

/-!
# The forwarded calls of an emulated operator

An emulated honest operator forwards the calls of a class `p` of its local calls.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open PFunctor.FreeM (costWith cost costWith_mono costWith_le_cost_add)

noncomputable section

namespace ThresholdLeanXmss.Dkg

variable {C : Committee} {ι : Type} {hs : OracleSpec ι}

/-! ## The forwarded calls of the programs -/

section Programs

variable {E : Type} (p : (unifSpec + hs).Domain → Prop) [DecidablePred p]

/-- The charge of the local calls of the class `p`. -/
abbrev indicator (t : (unifSpec + hs).Domain) : ℕ := if p t then 1 else 0

/-- A local computation forwards at most the calls of `p` as a computation of an operator. -/
private theorem cost_liftComp_party {α : Type} (oa : OracleComp (unifSpec + hs) α) :
    cost (partyCharge (E := E) (C := C) (indicator p)) (liftComp oa (PartySpec hs C E RealSpec)) ≤
      cost (fun t => (indicator p t : ℕ∞)) oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact le_rfl
  | query_bind t k ih =>
    have e : liftComp (liftM (OracleSpec.query t) >>= k) (PartySpec hs C E RealSpec) =
        (liftM ((PartySpec hs C E RealSpec).query (.inl (.inl t))) :
          OracleComp (PartySpec hs C E RealSpec) _) >>=
          fun u => liftComp (k u) (PartySpec hs C E RealSpec) := by
      rw [liftComp_bind]
      rcases t with _ | _ <;> rfl
    rw [e, cost, cost, costWith_query_bind, costWith_query_bind]
    exact add_le_add le_rfl (iSup_mono ih)

/-- An operator program forwards at most `n` calls on each path. -/
def PartyCost {α : Type} (x : PartyM hs C E RealSpec α) (n : ℕ∞) : Prop :=
  cost (partyCharge (indicator p)) x.run ≤ n

namespace PartyCost

variable {p} {α β : Type}

private theorem mono {x : PartyM hs C E RealSpec α} {n m : ℕ∞} (h : PartyCost p x n) (hnm : n ≤ m) :
    PartyCost p x m :=
  le_trans h hnm

private theorem pure (a : α) (n : ℕ∞) : PartyCost p (Pure.pure a : PartyM hs C E RealSpec α) n :=
  cost_pure_le _ _ _

private theorem failure (n : ℕ∞) : PartyCost p (failure : PartyM hs C E RealSpec α) n :=
  cost_pure_le _ _ _

private theorem bind {x : PartyM hs C E RealSpec α} {f : α → PartyM hs C E RealSpec β} {n m : ℕ∞}
    (h : PartyCost p x n) (hf : ∀ a, PartyCost p (f a) m) : PartyCost p (x >>= f) (n + m) := by
  unfold PartyCost
  rw [OptionT.run_bind]
  refine cost_bind_le_add h fun o => ?_
  cases o with
  | none => exact cost_pure_le _ _ _
  | some a => exact hf a

private theorem bind_zero {x : PartyM hs C E RealSpec α} {f : α → PartyM hs C E RealSpec β} {m : ℕ∞}
    (h : PartyCost p x 0) (hf : ∀ a, PartyCost p (f a) m) : PartyCost p (x >>= f) m := by
  simpa using bind h hf

private theorem localStep {oa : OracleComp (unifSpec + hs) α} {n : ℕ} (h : IsQueryBoundP oa p n) :
    PartyCost p (Dkg.localStep oa : PartyM hs C E RealSpec α) n := by
  unfold PartyCost Dkg.localStep
  change cost _ (liftComp oa (PartySpec hs C E RealSpec) >>= fun a => Pure.pure (some a)) ≤ (n : ℕ∞)
  exact (cost_bind_le_add (m := 0) ((cost_liftComp_party p oa).trans
    ((isQueryBoundP_iff_cost_le oa p n).1 h)) fun a => cost_pure_le _ (some a) 0).trans
    (le_of_eq (add_zero _))

private theorem require (P : Prop) : PartyCost p (Dkg.require P : PartyM hs C E RealSpec Unit) 0 := by
  unfold Dkg.require
  split_ifs
  · exact pure _ _
  · exact failure _

private theorem exchange (outbox : Mail C E) :
    PartyCost p (Dkg.exchange outbox : PartyM hs C E RealSpec _) 0 := by
  unfold Dkg.exchange PartyCost
  rw [OptionT.run_bind, OptionT.run_lift]
  refine (cost_bind_le_add (n := 0) (m := 0) ?_ fun o => ?_).trans (by simp)
  · refine (cost_bind_le_add (m := 0) (cost_query_le _) fun _ => cost_pure_le _ _ _).trans
      (by simp [partyCost])
  · rcases o with _ | inbox
    · exact cost_pure_le _ _ _
    · dsimp only [Option.elim]
      split_ifs <;> exact cost_pure_le _ _ _

end PartyCost

end Programs

/-! ## Query bounds on lists -/

theorem isQueryBoundP_mapM {κ α β : Type} {spec : OracleSpec κ} {p : κ → Prop} [DecidablePred p]
    (f : α → OracleComp spec β) (n : α → ℕ) (hf : ∀ a, IsQueryBoundP (f a) p (n a)) :
    ∀ xs : List α, IsQueryBoundP (xs.mapM f) p (xs.map n).sum
  | [] => isQueryBoundP_pure _ _ _
  | a :: xs => by
    rw [List.mapM_cons, List.map_cons, List.sum_cons]
    exact isQueryBoundP_bind (hf a) fun _ _ => (isQueryBoundP_bind (isQueryBoundP_mapM f n hf xs)
      fun _ _ => isQueryBoundP_pure p _ 0).mono (by omega)

private theorem isQueryBoundP_mapM_zero {κ α β : Type} {spec : OracleSpec κ} {p : κ → Prop}
    [DecidablePred p] (f : α → OracleComp spec β) (hf : ∀ a, IsQueryBoundP (f a) p 0)
    (xs : List α) : IsQueryBoundP (xs.mapM f) p 0 := by
  simpa using isQueryBoundP_mapM f (fun _ => 0) hf xs

private theorem isQueryBoundP_flatMapM {κ α β : Type} {spec : OracleSpec κ} {p : κ → Prop}
    [DecidablePred p] (f : α → OracleComp spec (List β)) (n : ℕ)
    (hf : ∀ a, IsQueryBoundP (f a) p n) :
    ∀ xs : List α, IsQueryBoundP (xs.flatMapM f) p (xs.length * n)
  | [] => isQueryBoundP_pure _ _ _
  | a :: xs => by
    rw [List.flatMapM_cons]
    refine (isQueryBoundP_bind (hf a) fun _ _ => isQueryBoundP_bind
      (isQueryBoundP_flatMapM f n hf xs) fun _ _ => isQueryBoundP_pure p _ 0).mono ?_
    simp only [List.length_cons]
    ring_nf
    omega

/-! ## The hash calls of an emulated operator -/

/-- The hash calls of `hash` in the class `p`: no setup hash and no stream is in it, and a call of
`lanes` or of the PRF is at most one. -/
structure HashCost (p : (unifSpec + hs).Domain → Prop) [DecidablePred p]
    (hash : Hash C (OracleComp (unifSpec + hs))) : Prop where
  lanes : ∀ x, IsQueryBoundP (hash.lanes x) p 1
  prf : ∀ seed x, IsQueryBoundP (hash.prf seed x) p 1
  commit : ∀ phase i j reveal, IsQueryBoundP (hash.commit phase i j reveal) p 0
  derive : ∀ phase kind parts, IsQueryBoundP (hash.derive phase kind parts) p 0
  sharedKeys : ∀ phase keys, IsQueryBoundP (hash.sharedKeys phase keys) p 0
  copy : ∀ values, IsQueryBoundP (hash.copy values) p 0
  history : ∀ values, IsQueryBoundP (hash.history values) p 0
  digest : ∀ salt history, IsQueryBoundP (hash.digest salt history) p 0
  coinKey : ∀ tag label values, IsQueryBoundP (hash.coinKey tag label values) p 0
  expand : ∀ key index, IsQueryBoundP (hash.expand key index) p 0
  voteSeed : ∀ publicParam, IsQueryBoundP (hash.voteSeed publicParam) p 0
  voteTop : ∀ leaves root, IsQueryBoundP (hash.voteTop leaves root) p 0
  voteBottom : ∀ b tree, IsQueryBoundP (hash.voteBottom b tree) p 0
  stream : ∀ name key ρ idx position, IsQueryBoundP (hash.stream name key ρ idx position) p 0
  coin : ∀ n, ¬ p (.inl n)

/-! ## The setups and the building blocks forward no call -/

section Blocks

variable {E : Type} {p : (unifSpec + hs).Domain → Prop} [DecidablePred p]
  {hash : Hash C (OracleComp (unifSpec + hs))} (hh : HashCost p hash)

include hh

private theorem deriveKeys_cost (phase : Phase) (i : C.Party) (view : C.Party → Parts C) :
    IsQueryBoundP (deriveKeys hash phase i view) p 0 := by
  unfold deriveKeys
  split_ifs <;> refine isQueryBoundP_bind_zero _ _ ?_ fun _ => isQueryBoundP_bind_zero _ _
    (isQueryBoundP_mapM_zero (p := p) _ (fun T => ?_) _) fun _ => isQueryBoundP_bind_zero _ _
      (isQueryBoundP_mapM_zero (p := p) _ (fun j => ?_) _) fun _ => isQueryBoundP_pure _ _ _
  all_goals first
    | exact isQueryBoundP_pure _ _ _
    | exact hh.derive _ _ _
    | (split_ifs
       · exact hh.derive _ _ _
       · exact isQueryBoundP_pure _ _ _)
    | (split
       · exact isQueryBoundP_pure _ _ _
       · exact hh.derive _ _ _)

/-- A setup with commit, reveal and echo forwards no call. -/
private theorem commitRevealEcho_cost (phase : Phase) (i : C.Party) (own : Parts C) :
    PartyCost (E := E) p (commitRevealEcho hash phase i own) 0 := by
  unfold commitRevealEcho
  refine PartyCost.bind_zero (PartyCost.localStep (isQueryBoundP_mapM_zero (p := p) _
    (fun j => hh.commit _ _ _ _) _)) fun _ => ?_
  refine PartyCost.bind_zero (PartyCost.exchange _) fun _ => ?_
  refine PartyCost.bind_zero (PartyCost.exchange _) fun _ => ?_
  refine PartyCost.bind_zero (PartyCost.localStep (isQueryBoundP_mapM_zero (p := p) _
    (fun j => hh.commit _ _ _ _) _)) fun _ => ?_
  refine PartyCost.bind_zero (PartyCost.require _) fun _ => ?_
  refine PartyCost.bind_zero (PartyCost.localStep (deriveKeys_cost hh _ _ _)) fun _ => ?_
  refine PartyCost.bind_zero (PartyCost.localStep (isQueryBoundP_mapM_zero (p := p) _
    (fun j => hh.sharedKeys _ _) _)) fun _ => ?_
  refine PartyCost.bind_zero (PartyCost.exchange _) fun _ => ?_
  exact PartyCost.bind_zero (PartyCost.require _) fun _ => PartyCost.pure _ _

theorem seedGenWith_cost (i : C.Party) (parts : Parts C) :
    PartyCost (E := E) p (seedGenWith hash i parts) 0 := by
  unfold seedGenWith
  exact PartyCost.bind_zero (commitRevealEcho_cost hh _ _ _) fun _ => PartyCost.pure _ _

private theorem prgBits_cost (name : KeyName C) (key : Seed) (ρ idx count : ℕ) :
    IsQueryBoundP (prgBits hash name key ρ idx count) p 0 :=
  isQueryBoundP_bind_zero _ _ (isQueryBoundP_mapM_zero (p := p) _ (fun _ => hh.stream _ _ _ _ _) _)
    fun _ => isQueryBoundP_pure _ _ _

theorem bitCodec_cost (name : KeyName C) (key : Seed) (ρ idx count : ℕ) :
    IsQueryBoundP ((bitCodec hash (E := E)).draw name key ρ idx count) p 0 :=
  prgBits_cost hh name key ρ idx count

variable [Field E] [Algebra Bit E] (K : Constants C E) (ctx : Context C)

theorem elementCodec_cost (name : KeyName C) (key : Seed) (ρ idx count : ℕ) :
    IsQueryBoundP ((elementCodec hash K).draw name key ρ idx count) p 0 :=
  isQueryBoundP_bind_zero _ _ (prgBits_cost hh _ _ _ _ _) fun _ => isQueryBoundP_pure _ _ _

end Blocks

/-! ## The forwarded calls of a ceremony -/

section Ceremony

variable {E : Type} {p : (unifSpec + hs).Domain → Prop} [DecidablePred p]
  {hash : Hash C (OracleComp (unifSpec + hs))} (hh : HashCost p hash)

include hh

theorem F_cost (seeds : C.Term → Seed) (x : Tsig.Point) :
    IsQueryBoundP (Tsig.F hash.toHash seeds x) p C.terms.length := by
  unfold Tsig.F
  refine (isQueryBoundP_bind (isQueryBoundP_mapM (p := p) _ (fun _ => 1) (fun T => hh.prf _ _) _)
    fun _ _ => isQueryBoundP_pure p _ 0).mono (le_of_eq ?_)
  simp

theorem inputShares_cost (ctx : Context C) (job : Job) :
    PartyCost (E := E) p (inputShares hash ctx job)
      ((job.points.length * C.terms.length : ℕ) : ℕ∞) := by
  unfold inputShares
  refine (PartyCost.bind (m := 0) (PartyCost.localStep ((isQueryBoundP_mapM (p := p) _
    (fun _ => job.points.length) (fun T => ?_) _).mono (le_of_eq ?_))) fun _ =>
      PartyCost.pure _ _).mono (le_of_eq (add_zero _))
  · split_ifs
    · exact (isQueryBoundP_flatMapM _ 1 (fun x => (isQueryBoundP_map_iff _ _ _).2
        (hh.prf _ _)) _).mono (le_of_eq (mul_one _))
    · exact isQueryBoundP_pure _ _ _
  · simp [mul_comm]

end Ceremony

/-! ## The forwarded calls of a run of a tree -/

section Tree

variable {E : Type} {p : (unifSpec + hs).Domain → Prop} [DecidablePred p]
  {hash : Hash C (OracleComp (unifSpec + hs))} (hh : HashCost p hash)

theorem otsLeafHash_cost (H : Array UInt64 → OracleComp (unifSpec + hs) Lanes4)
    (hH : ∀ x, IsQueryBoundP (H x) p 1) (publicParam : PublicParam) (layer : Layer) (e : UInt32)
    (ends : Vector Digest V) : IsQueryBoundP (otsLeafHash H publicParam layer e ends) p 1 :=
  (isQueryBoundP_iff_isChargeBound p _ _).2 (isChargeBound_otsLeafHash (w := fun _ => 1)
    (fun x => (isQueryBoundP_iff_isChargeBound p _ _).1 (hH x)) _ _ _ _)

end Tree

end ThresholdLeanXmss.Dkg
