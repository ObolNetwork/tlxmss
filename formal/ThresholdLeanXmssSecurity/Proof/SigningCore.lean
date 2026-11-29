import ThresholdLeanXmssSecurity.Proof.SigningSecurity

/-!
# The core of the signing security

The flagged game of the signing core.

* `flaggedRun` runs the game of `keyedRun` with a flag. The flag records a call of the forger on a
  key that the corrupt operators do not hold at the time of the call, namely `H16(seed_T ‖ x)` for a
  hidden term `T` or `H16(K_ij ‖ x ‖ m ‖ J)` for a hidden pair (`hiddenHit`). The flag changes nothing
  else (`keyedRun_eq_flaggedRun`).
* `commitmentInput_injective` states that the input of the commitment hash is injective.
-/

open OracleComp OracleSpec HashSig LeanXmss ENNReal

noncomputable section

namespace ThresholdLeanXmssSecurity

open ThresholdLeanXmss TprfSecurityProof SigningSecurityProof

namespace SigningCoreProof

variable {C : Committee} (prims : Primitives)

/-! ## The flag of a call on a hidden key -/

open Classical in
/-- A call of the forger names a key that the corrupt operators `D` do not hold. -/
def hiddenHit (x : Keys3 C) (D : Finset C.Party) : (LocalSpec C).Domain → Bool
  | .inr (.inl (.prf s _)) => decide (∃ T, s = x.2.1 T ∧ ¬Revealed D (.inl T))
  | .inr (.inl (.mask k _ _ _)) => decide (∃ p, k = x.2.2 p ∧ ¬Revealed D (.inr p))
  | _ => false

/-- The lift of the honest computations in `tsigGameWith worldRoles`. -/
abbrev honestLift {β : Type} (oa : OracleComp (RoSpec C) β) : OracleComp (WorldSpec C) β :=
  worldRoles.honest (liftComp oa _)

/-- The oracles of `tsigGameWith worldRoles`. -/
def gameOracles (dealt : Dealt C (OracleComp (WorldSpec C))) :
    QueryImpl (LocalSpec C + TsigSpec C) (StateT (TsigState C) (OracleComp (WorldSpec C))) :=
  ((fun t => StateT.lift (worldRoles.adversary (OracleComp.lift (OracleSpec.query t))) :
      QueryImpl (LocalSpec C) (StateT (TsigState C) (OracleComp (WorldSpec C)))) +
    tsigOracles (fun oa => honestLift oa) dealt : QueryImpl _ _)

/-- The oracles of `tsigGameWith worldRoles` with the flag of `hiddenHit`. -/
def flaggedOracles (x : Keys3 C) (dealt : Dealt C (OracleComp (WorldSpec C))) :
    QueryImpl (LocalSpec C + TsigSpec C) (StateT (TsigState C × Bool) (OracleComp (WorldSpec C)))
  | .inl t => StateT.mk fun p => (fun a => (a, (p.1, p.2 || hiddenHit x p.1.corrupt t))) <$>
      worldRoles.adversary (OracleComp.lift (OracleSpec.query t))
  | .inr q => StateT.mk fun p => (fun z => (z.1, (z.2, p.2))) <$>
      (tsigOracles (fun oa => honestLift oa) dealt q).run p.1

/-- The initial state of the game. -/
def tsigInit : TsigState C := ⟨∅, fun _ => none, [], fun _ => none⟩

/-- The verification and the freshness check of `tsigGameWith worldRoles`, after the forger. -/
def tsigFinish (dealt : Dealt C (OracleComp (WorldSpec C))) :
    Forgery × TsigState C → OracleComp (WorldSpec C) (Bool × TsigState C × Forgery)
  | (forgery, st) => do
    let verified ← honestLift (tweakable (Verification.verifyWithHash ⟨dealt.top.root, dealt.parameter⟩ forgery.message
      forgery.signature))
    let fresh ← if (signersAt st forgery.signature.leafIndex forgery.message).card < C.t then pure true else do
      let honest ← honestSignature (fun oa => honestLift oa) dealt forgery.signature.leafIndex forgery.message
      pure (decide (honest ≠ some forgery.signature))
    pure (verified && fresh, st, forgery)

theorem tsigGameWith_eq (dealt : Dealt C (OracleComp (WorldSpec C))) (A : TsigAdversary C) :
    tsigGameWith worldRoles dealt A =
      (simulateQ (gameOracles dealt) (A ⟨dealt.top.root, dealt.parameter⟩ dealt.top)).run tsigInit >>=
        tsigFinish dealt := by
  unfold tsigGameWith
  refine bind_congr fun p => ?_
  obtain ⟨forgery, st⟩ := p
  simp only [forgeryWins, tsigFinish, bind_assoc, pure_bind]
  refine bind_congr fun verified => ?_
  split <;> simp

/-- A run of the flagged oracles forgets the flag. -/
theorem simulateQ_run_forget {ι : Type} {spec : OracleSpec ι} {σ τ α : Type} {m : Type → Type} [Monad m]
    [LawfulMonad m] (impl₁ : QueryImpl spec (StateT (σ × τ) m)) (impl₂ : QueryImpl spec (StateT σ m))
    (h : ∀ t s b, (fun z => (z.1, z.2.1)) <$> (impl₁ t).run (s, b) = (impl₂ t).run s)
    (oa : OracleComp spec α) (s : σ) (b : τ) :
    (fun z => (z.1, z.2.1)) <$> (simulateQ impl₁ oa).run (s, b) = (simulateQ impl₂ oa).run s := by
  induction oa using OracleComp.inductionOn generalizing s b with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind, map_bind]
    rw [← h t s b, bind_map_left]
    exact bind_congr fun z => ih _ _ _

theorem flaggedOracles_forget (x : Keys3 C) (dealt : Dealt C (OracleComp (WorldSpec C)))
    (t : (LocalSpec C + TsigSpec C).Domain) (s : TsigState C) (b : Bool) :
    (fun z => (z.1, z.2.1)) <$> (flaggedOracles x dealt t).run (s, b) = (gameOracles dealt t).run s := by
  rcases t with t | q
  · simp [flaggedOracles, gameOracles]
  · simp [flaggedOracles, gameOracles, Functor.map_map]

/-- The game of `gameAfter` with the flag of `hiddenHit`. -/
def flaggedAfter (A : TsigAdversary C) (x : Keys3 C) : OracleComp (WorldSpec C) (Bool × Bool) := do
  let value := fun p => liftFree (prfValue x.2.1 p)
  let some (.top top) ← referenceTree (fun oa => liftFree (tweakable oa)) value x.1 emptyTop .top
    | pure (false, false)
  let dealt := dealtWith (fun oa => liftFree oa) x.1 (dealtKeys x.1 x.2.1 x.2.2) top value
  let r ← (simulateQ (flaggedOracles x dealt) (A ⟨dealt.top.root, dealt.parameter⟩ dealt.top)).run
    (tsigInit, false)
  (fun w => (w.1, r.2.2)) <$> tsigFinish dealt (r.1, r.2.1)

theorem flaggedAfter_forget (A : TsigAdversary C) (x : Keys3 C) :
    (fun w => w.1) <$> flaggedAfter A x = gameAfter A x := by
  unfold flaggedAfter gameAfter
  rw [map_bind]
  refine bind_congr fun r => ?_
  rcases r with _ | (top | tree)
  · simp
  · simp only [map_bind, Functor.map_map]
    rw [tsigGameWith_eq, map_bind, ← simulateQ_run_forget _ _ (flaggedOracles_forget x _) _ _ false,
      bind_map_left]
  · simp


/-! ## The flagged run -/

theorem runSigningWorld_map {α β : Type} (f : α → β) (oa : OracleComp (WorldSpec C) α) :
    runSigningWorld prims (f <$> oa) = Prod.map f id <$> runSigningWorld prims oa := by
  unfold runSigningWorld
  simp only [simulateQ_map, WriterT.run_map, StateT.run'_eq, StateT.run_map, Functor.map_map]
  erw [Functor.map_map]
  rfl

/-- `keyedRun` with the flag of `hiddenHit`. -/
def flaggedRun (A : TsigAdversary C) : ProbComp (Keys3 C × ((Bool × Bool) × ℕ)) :=
  keyGen3 >>= fun x => (fun r => (x, r)) <$> runSigningWorld prims (flaggedAfter A x)

/-- The flag changes nothing else. -/
theorem keyedRun_eq_flaggedRun (A : TsigAdversary C) :
    keyedRun prims A = (fun z => (z.1, (z.2.1.1, z.2.2))) <$> flaggedRun prims A := by
  unfold keyedRun flaggedRun
  rw [map_bind]
  refine bind_congr fun x => ?_
  rw [← flaggedAfter_forget, runSigningWorld_map, Functor.map_map, Functor.map_map]
  rfl

/-! ## The opened randomizer (step 3 of the plan, the first obligation) -/

/-- `bytesLE_injective` of leanVM (`LeanXmss/Bytes.lean`). The package builds only `LeanXmss.Scheme`
and `LeanXmss.Statement`, so the lemma is repeated here. -/
theorem bytesLE_inj {n : Nat} {x y : BitVec (8 * n)} (h : littleEndianBytes n x = littleEndianBytes n y) : x = y := by
  have hfun := List.ofFn_inj.mp h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hj : i / 8 < n := by omega
  have hbyte := congrFun hfun ⟨i / 8, hj⟩
  have hbits : (x.extractLsb' (8 * (i / 8)) 8) = (y.extractLsb' (8 * (i / 8)) 8) := by
    simpa using congrArg UInt8.toBitVec hbyte
  have hlsb := congrArg (fun b : BitVec 8 => b.getLsbD (i % 8)) hbits
  simp only [BitVec.getLsbD_extractLsb'] at hlsb
  have hmod : i % 8 < 8 := by omega
  have hsum : 8 * (i / 8) + i % 8 = i := by omega
  simpa [hmod, hsum] using hlsb

theorem bytesLE_len (n : Nat) (x : BitVec (8 * n)) : (littleEndianBytes n x).length = n := by
  simp [littleEndianBytes]

/-- `c_e` determines its opening: the input of `c_e` determines `ρ`, by the byte layout of leanVM. -/
theorem commitmentInput_injective (P : PublicParameter) (e : KeyIndex) :
    Function.Injective (commitmentInput P e) := by
  intro ρ ρ' h
  unfold commitmentInput at h
  obtain ⟨h, -⟩ := List.append_inj' h (bytesLE_len 16 0 |>.trans (bytesLE_len 16 0).symm)
  obtain ⟨-, h⟩ := List.append_inj' h ((bytesLE_len 16 (ρ : BitVec (8 * 16))).trans
    (bytesLE_len 16 (ρ' : BitVec (8 * 16))).symm)
  exact bytesLE_inj h

/-! ## The stage interfaces -/

/-! ## The core for fixed keys -/

end SigningCoreProof

end ThresholdLeanXmssSecurity
