module

public import ThresholdLeanXmss.Proofs.Unforgeability.Tprf.HopFacts

/-!
# Small checks of the simulation claim

Each check is a fact that a wrong statement of the simulation claim does not have.

- The four-query test is for a mask with no quorum in its input. The four shares of operator 0 sum to
  zero for each hash function. A simulator that gives four independent values there is wrong.
- The single-seed test is for a corruption answer with one seed of a term that the operator is in.
  The operators of that term then have each seed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Tprf

open OracleComp OracleSpec
open EthLib.Cryptography EthLib.Cryptography.Xmss
open EthLib.Cryptography.HashSig (HashOutput)
open EthLib.Cryptography.Hash.Keccak (Lanes2 digestEquiv DIGEST_LEN_256)
open Tsig (Point Dealer)

variable {C : Committee}

/-- The simulator gets no value of `f` at the start. -/
theorem exposedValue_empty (x : Point) : exposedValue (Log.empty : Log C) x = pure none := by
  simp [exposedValue, not_exposed_empty]

/-- The log refuses a corruption that gives `t` corrupt operators. -/
theorem step_corrupt_at_cap (oneContext : Bool) (log : Log C) (i : C.Party)
    (hcard : log.corrupt.card = C.t - 1) (hi : i ∉ log.corrupt) :
    log.step oneContext (.corrupt i) = none := by
  simp [Log.step, Finset.card_insert_of_notMem hi, hcard]

/-- A corrupt operator gets no share. -/
theorem step_eval_corrupt (oneContext : Bool) (log : Log C) (i : C.Party) (J : C.Quorum) (x : Point)
    (ec : Message) (hi : i ∈ log.corrupt) : log.step oneContext (.eval i J x ec) = none := by
  simp [Log.step, hi]

/-- With one context for each point, a point gives no share under a second context. -/
theorem step_eval_second_context (log : Log C) (i : C.Party) (J : C.Quorum) (x : Point) (ec ec' : Message)
    (hx : log.context x = some ec') (hne : ec' ≠ ec) : log.step true (.eval i J x ec) = none := by
  simp [Log.step, hx, hne]

/-- A corruption gives no seed of a term that the operator does not hold. -/
theorem keys_seed_of_mem (master : MasterKey C) (i : C.Party) (T : C.Term) (hi : i ∈ T.1) :
    (master.keys i).seed T = ⟨0, 0, 0, 0⟩ := by
  simp [MasterKey.keys, Committee.holders, hi]

/-- The answer to a corruption in the signing is the answer of the threshold-PRF experiment with `P`
of the dealer. -/
theorem dealer_keys_eq (dealer : Dealer C) (i : C.Party) :
    dealer.keys i = ((⟨dealer.seeds, dealer.pairKeys⟩ : MasterKey C).keys i).withParam dealer.publicParam :=
  rfl

/-- A share does not read the public parameter. -/
theorem eval_withParam {m : Type → Type} [Monad m] (hash : Tsig.Hash C m) (keys : OperatorKeys C)
    (publicParam : PublicParam) (i : C.Party) (J : C.Quorum) (x : Point) (ec : Message) :
    Tsig.eval hash (keys.withParam publicParam) i J x ec = evalShare hash keys i J x ec :=
  rfl

/-- A PRF with no key in its input gives an `F` that does not depend on the master key. So a
distinguisher computes `F(x)` with its own hash calls, and no simulator knows `f(x)` at that
time. -/
theorem F_of_keyless_prf {m : Type → Type} [Monad m] (hash : Tsig.Hash C m) (prf : Point → m Digest)
    (seeds seeds' : C.Term → Seed) (x : Point) :
    Tsig.F { hash with prf := fun _ => prf } seeds x = Tsig.F { hash with prf := fun _ => prf } seeds' x :=
  rfl

/-- A corruption answer that leaks each seed gives `F` of the master key after one corruption. -/
theorem F_of_leaked_seeds {m : Type → Type} [Monad m] (hash : Tsig.Hash C m) (master : MasterKey C)
    (i : C.Party) (x : Point) :
    Tsig.F hash ({ master.keys i with seed := master.seeds } : OperatorKeys C).seed x = Tsig.F hash master.seeds x :=
  rfl

/-- The two tags differ, so a PRF input is never a mask input. -/
theorem tag_prf_ne_mask : Tsig.tag "thlxmss-prf" ≠ Tsig.tag "thlxmss-mask" := by
  decide +kernel

/-- A tag has 32 bytes. -/
theorem tag_length : (Tsig.tag "thlxmss-prf").length = 32 ∧ (Tsig.tag "thlxmss-mask").length = 32 := by
  decide +kernel

/-! ## The four-query test -/

/-- The terms of a share of operator `i` do not depend on the quorum, if `i` is its least member. -/
theorem L_of_least {J : C.Quorum} {i : C.Party} (hi : i ∈ J.1) (hleast : ∀ j ∈ J.1, i ≤ j) :
    Tsig.L J i = Finset.univ.filter fun T : C.Term => i ∉ T.1 := by
  ext T
  simp only [Tsig.L, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun h => (Finset.mem_sdiff.mp (Finset.mem_of_min h)).2, fun h => le_antisymm ?_ ?_⟩
  · exact Finset.min_le (Finset.mem_sdiff.mpr ⟨hi, h⟩)
  · exact Finset.le_min fun j hj => WithTop.coe_le_coe.mpr (hleast j (Finset.mem_sdiff.mp hj).1)

/-- A share on a hash that is a function, as the sum of its terms and its masks. -/
theorem eval_function (prf : Seed → Point → Digest) (mask : Seed → Point → Message → C.Quorum → Digest)
    (keys : Tsig.Keys C) (i : C.Party) (J : C.Quorum) (x : Point) (ec : Message) :
    Tsig.eval (m := Id) ⟨fun _ => pure ⟨0, 0, 0, 0⟩, fun seed x => pure (prf seed x),
      fun key x ec J => pure (mask key x ec J)⟩ keys i J x ec =
    pure ((((C.terms.filter (· ∈ Tsig.L J i)).map fun T => prf (keys.seed T) x) ++
      ((C.parties.filter fun j => j ∈ J.1 ∧ j ≠ i).map fun j => mask (keys.pairKey j) x ec J)).foldl
        Tsig.xor ⟨0, 0⟩) := by
  simp only [Tsig.eval, List.mapM_pure, pure_bind]

/-- Four shares with one sum of terms and the masks of a cycle sum to zero. -/
theorem xor_cycle (s a b c d : Digest) :
    Tsig.xor (Tsig.xor (Tsig.xor (Tsig.xor s a) b) (Tsig.xor (Tsig.xor s b) c))
      (Tsig.xor (Tsig.xor (Tsig.xor s c) d) (Tsig.xor (Tsig.xor s a) d)) = ⟨0, 0⟩ := by
  have h : ∀ s a b c d : UInt64,
      (s ^^^ a ^^^ b) ^^^ (s ^^^ b ^^^ c) ^^^ ((s ^^^ c ^^^ d) ^^^ (s ^^^ a ^^^ d)) = 0 := fun s a b c d => by
    have e : (s ^^^ a ^^^ b) ^^^ (s ^^^ b ^^^ c) ^^^ ((s ^^^ c ^^^ d) ^^^ (s ^^^ a ^^^ d)) =
        ((s ^^^ s) ^^^ (s ^^^ s)) ^^^ ((a ^^^ a) ^^^ (b ^^^ b)) ^^^ ((c ^^^ c) ^^^ (d ^^^ d)) := by ac_rfl
    rw [e]
    simp
  simp only [Tsig.xor, Lanes2.mk.injEq]
  exact ⟨h _ _ _ _ _, h _ _ _ _ _⟩

/-- The committee with `t = 3` and five operators. -/
def committee3 : Committee := ⟨3, by decide⟩

/-- Operator `k` of `committee3`. -/
def party3 (k : Fin 5) : committee3.Party := Fin.cast (by decide) k

/-- The quorum `{0, a, b}` of `committee3`. -/
def quorum3 (a b : Fin 5) (h : ({party3 0, party3 a, party3 b} : Finset committee3.Party).card = committee3.t) :
    committee3.Quorum := ⟨_, h⟩

/-- The other signers of operator 0 in the quorum `{0, a, b}`. -/
theorem parties_quorum3 (a b : Fin 5) (h) (ha : 0 < a) (hab : a < b) :
    (committee3.parties.filter fun j => j ∈ (quorum3 a b h).1 ∧ j ≠ party3 0) = [party3 a, party3 b] := by
  revert a b
  decide +kernel

/-- The share of operator 0 in the quorum `{0, a, b}`. Its terms do not depend on `a` and `b`. -/
theorem eval_quorum3 (prf : Seed → Point → Digest) (mask : Seed → Point → Message → committee3.Quorum → Digest)
    (keys : Tsig.Keys committee3) (x : Point) (ec : Message) (a b : Fin 5) (h) (ha : 0 < a) (hab : a < b) :
    Tsig.eval (m := Id) ⟨fun _ => pure ⟨0, 0, 0, 0⟩, fun seed x => pure (prf seed x),
      fun key x ec J => pure (mask key x ec J)⟩ keys (party3 0) (quorum3 a b h) x ec =
    pure (Tsig.xor (Tsig.xor
      (((committee3.terms.filter fun T => party3 0 ∉ T.1).map fun T => prf (keys.seed T) x).foldl Tsig.xor ⟨0, 0⟩)
      (mask (keys.pairKey (party3 a)) x ec (quorum3 a b h)))
      (mask (keys.pairKey (party3 b)) x ec (quorum3 a b h))) := by
  have hL : Tsig.L (quorum3 a b h) (party3 0) = Finset.univ.filter fun T : committee3.Term => party3 0 ∉ T.1 :=
    L_of_least (by simp [quorum3]) fun j _ => Fin.le_def.mpr (Nat.zero_le j.val)
  rw [eval_function, parties_quorum3 a b h ha hab, hL]
  simp [List.foldl_append]

/-- With a mask that has no quorum in its input, four shares of operator 0 at one point for one
message sum to zero, for each hash function. The quorums are `{0, 1, 2}`, `{0, 2, 3}`, `{0, 3, 4}`
and `{0, 4, 1}`. -/
theorem four_shares_cancel (prf : Seed → Point → Digest) (mask : Seed → Point → Message → Digest)
    (keys : Tsig.Keys committee3) (x : Point) (ec : Message) :
    let share := fun J : committee3.Quorum => Id.run (Tsig.eval (m := Id) ⟨fun _ => pure ⟨0, 0, 0, 0⟩,
      fun seed x => pure (prf seed x), fun key x ec _ => pure (mask key x ec)⟩ keys (party3 0) J x ec)
    Tsig.xor (Tsig.xor (share (quorum3 1 2 (by decide +kernel))) (share (quorum3 2 3 (by decide +kernel))))
      (Tsig.xor (share (quorum3 3 4 (by decide +kernel))) (share (quorum3 1 4 (by decide +kernel)))) = ⟨0, 0⟩ := by
  intro share
  have h := fun (a b : Fin 5) h (ha : 0 < a) (hab : a < b) =>
    eval_quorum3 prf (fun key x ec _ => mask key x ec) keys x ec a b h ha hab
  simp only [share, h 1 2 _ (by decide) (by decide), h 2 3 _ (by decide) (by decide),
    h 3 4 _ (by decide) (by decide), h 1 4 _ (by decide) (by decide)]
  exact xor_cycle _ _ _ _ _

/-- The four replies with one-bit values, for a mask with no quorum in its input. `s` is the sum of
the terms of operator 0, and `m j` is the mask of operator 0 with operator `j + 1`. -/
def mutantReplies (s : Bool) (m : Fin 4 → Bool) : Fin 4 → Bool := fun k => (s ^^ m k) ^^ m (k + 1)

/-- The four replies with one-bit values, for the masks of the scheme. Each quorum has its own two
masks. -/
def schemeReplies (s : Bool) (m : Fin 4 → Fin 2 → Bool) : Fin 4 → Bool := fun k => (s ^^ m k 0) ^^ m k 1

/-- The sum of four replies. -/
def parity (v : Fin 4 → Bool) : Bool := ((v 0 ^^ v 1) ^^ v 2) ^^ v 3

/-- For a mask with no quorum, the law of the four replies is uniform on the 8 transcripts with
sum zero. A simulator with four independent uniform replies has 16 transcripts. -/
theorem mutant_law (v : Fin 4 → Bool) :
    (Finset.univ.filter fun p : Bool × (Fin 4 → Bool) => mutantReplies p.1 p.2 = v).card =
      if parity v then 0 else 4 := by
  revert v
  decide +kernel

/-- For the masks of the scheme, the law of the four replies is uniform on all 16 transcripts, as
four independent uniform replies. -/
theorem scheme_law (v : Fin 4 → Bool) :
    (Finset.univ.filter fun p : Bool × (Fin 4 → Fin 2 → Bool) => schemeReplies p.1 p.2 = v).card = 32 := by
  revert v
  decide +kernel

/-! ## The single-seed test -/

/-- Each other term has a holder in the term `T`. -/
theorem exists_holder_in_term {T T' : C.Term} (h : T' ≠ T) : ∃ i ∈ T.1, i ∈ C.holders T' := by
  by_contra hnone
  refine h (Subtype.ext (Finset.eq_of_subset_of_card_le (fun i hi => ?_) (by rw [T.2, T'.2])).symm)
  by_contra hi'
  exact hnone ⟨i, hi, by simpa [Committee.holders] using hi'⟩

/-- A wrong corruption answer. The operator `leaker` also gets the seed of the term `T`. -/
def leakyAnswer (master : MasterKey C) (T : C.Term) (leaker i : C.Party) : OperatorKeys C :=
  if i = leaker then { master.keys i with seed := Function.update (master.keys i).seed T (master.seeds T) }
  else master.keys i

/-- If an operator in `T` gets the seed of `T`, then the `t - 1` operators of `T` have each
seed. They compute `F` with tagged hash calls while no point is exposed. -/
theorem leakyAnswer_seeds (master : MasterKey C) (T : C.Term) (leaker : C.Party) (hleaker : leaker ∈ T.1)
    (T' : C.Term) : ∃ i ∈ T.1, (leakyAnswer master T leaker i).seed T' = master.seeds T' := by
  by_cases h : T' = T
  · subst h
    exact ⟨leaker, hleaker, by simp [leakyAnswer]⟩
  · obtain ⟨i, hi, hholder⟩ := exists_holder_in_term h
    refine ⟨i, hi, ?_⟩
    unfold leakyAnswer
    split
    · simp [Function.update_of_ne h, MasterKey.keys, hholder]
    · simp [MasterKey.keys, hholder]

/-- The log accepts the corruption of each operator of a term. -/
theorem term_card_le (T : C.Term) : T.1.card ≤ C.t - 1 := T.2.le

/-! ## The first legal requests

A guard that refuses each share or each corruption passes the refusal tests. These checks show that
the guard of the two experiments accepts the first legal requests. -/

/-- The guard accepts the first share of an operator of the quorum at a point. -/
theorem step_eval_first (oneContext : Bool) (log : Log C) (i : C.Party) (J : C.Quorum) (x : Point)
    (ec : Message) (hi : i ∉ log.corrupt) (hJ : i ∈ J.1) (hx : log.context x = none) :
    (log.step oneContext (.eval i J x ec)).isSome := by
  simp [Log.step, hi, hJ, hx]

/-- With `t ≥ 2`, the guard accepts the first corruption. -/
theorem step_corrupt_first (oneContext : Bool) (log : Log C) (i : C.Party) (ht : 2 ≤ C.t)
    (hlog : log.corrupt = ∅) : (log.step oneContext (.corrupt i)).isSome := by
  simp [Log.step, hlog]
  omega

/-- The real experiment gives a share for each share that the guard accepts. -/
theorem realStep_eval_of_step (oneContext : Bool) (master : MasterKey C) (log next : Log C) (i : C.Party)
    (J : C.Quorum) (x : Point) (ec : Message) (h : log.step oneContext (.eval i J x ec) = some next) :
    realStep oneContext master log (.eval i J x ec) =
      (fun share => (some share, next)) <$> evalShare (hashRom C) (master.keys i) i J x ec := by
  simp only [realStep, h, bind_pure_comp]
  rfl

/-- The ideal experiment gives the share of the simulator for each share that the guard accepts. -/
theorem idealStep_eval_of_step (oneContext : Bool) (simulator : Simulator C)
    (st : Log C × Table × simulator.State) (next : Log C) (i : C.Party) (J : C.Quorum) (x : Point)
    (ec : Message) (h : st.1.step oneContext (.eval i J x ec) = some next) :
    idealStep oneContext simulator st (.inr (.eval i J x ec)) =
      (fun r => (some r.1.1, next, r.2, r.1.2)) <$> (runSimulator next (simulator.eval i J x ec) st.2.2).run st.2.1 := by
  simp only [idealStep, h, bind_pure_comp]
  rfl

/-- The real experiment gives the keys for each corruption that the guard accepts. -/
theorem realStep_corrupt_of_step (oneContext : Bool) (master : MasterKey C) (log next : Log C) (i : C.Party)
    (h : log.step oneContext (.corrupt i) = some next) :
    realStep oneContext master log (.corrupt i) = pure (some (master.keys i), next) := by
  simp only [realStep, h]
  rfl

/-- The ideal experiment gives the keys of the simulator for each corruption that the guard
accepts. -/
theorem idealStep_corrupt_of_step (oneContext : Bool) (simulator : Simulator C)
    (st : Log C × Table × simulator.State) (next : Log C) (i : C.Party)
    (h : st.1.step oneContext (.corrupt i) = some next) :
    idealStep oneContext simulator st (.inr (.corrupt i)) =
      (fun r => (some r.1.1, next, r.2, r.1.2)) <$> (runSimulator next (simulator.corrupt i) st.2.2).run st.2.1 := by
  simp only [idealStep, h, bind_pure_comp]
  rfl

/-! ## The constant distinguisher

The constant distinguisher `pure b` makes no tagged hash call, and each experiment returns `b`. -/

open EthLib.Cryptography.HashSig (HashSpec)
open EthLib.Cryptography.SufCma (Model randomOracleModel runIn)

/-- The constant distinguisher makes no tagged hash call. -/
theorem pure_isQueryBound (b : Bool) :
    IsQueryBoundP (pure b : OracleComp (DistinguisherSpec C) Bool) (IsDistinguisherHash C) 0 :=
  isQueryBoundP_pure _ _ _

/-- A game that returns `b` after its draws returns `b` in each model. -/
theorem runIn_bind_pure {α : Type} (model : Model HashSpec) (oa : OracleComp (unifSpec + HashSpec) α) (b : Bool) :
    Pr{let b' ← runIn model (oa >>= fun _ => pure b)}[b' = b] = 1 := by
  rw [prEvent_eq_one_iff]
  simp [runIn]

/-- The real experiment returns the result of the constant distinguisher. -/
theorem realExperiment_pure (oneContext : Bool) (b : Bool) :
    Pr{let b' ← runIn (randomOracleModel HashSpec) (realExperiment (C := C) oneContext (pure b))}[b' = b] = 1 :=
  runIn_bind_pure _ _ b

/-- The ideal experiment returns the result of the constant distinguisher, for each simulator. -/
theorem idealExperiment_pure (oneContext : Bool) (simulator : Simulator C) (b : Bool) :
    Pr{let b' ← runIn (randomOracleModel HashSpec) (idealExperiment oneContext simulator (pure b))}[b' = b] = 1 :=
  runIn_bind_pure _ _ b

end ThresholdLeanXmss.Tprf
