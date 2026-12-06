module

public import ThresholdLeanXmssDkg.Proofs.Mpc.ByteOracle.NaturalBlocks

/-!
# Local handlers for the executor and seed generation

Applying a handler to local oracle calls gives the same operator programs and seed generation
with the mapped hash.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

variable {ι ι' : Type} {hs : OracleSpec ι} {hs' : OracleSpec ι'} {C : Committee} {E : Type}
  {κ : Type} {G : OracleSpec κ} {P : Type}

variable (impl : QueryImpl (unifSpec + hs) (OracleComp (unifSpec + hs')))
  (hash : Hash C (OracleComp (unifSpec + hs)))

private theorem mapParty_run {σ α : Type} (x : StateT σ (PartyM hs C E G) α) (s : σ) :
    mapParty impl (x.run s) = (mapRun impl x).run s := rfl

private theorem simulateQ_publicImpl {α : Type} (oa : OracleComp PublicSpec α) :
    simulateQ impl (simulateQ (publicImpl hash.toHash) oa) =
      simulateQ (publicImpl (mapDkgHash (simulateQ impl) hash).toHash) oa :=
  QueryImpl.simulateQ_simulateQ_eq_of_apply (fun _ => rfl) oa

section Exec

variable [Field E] [Algebra Bit E] (K : Constants C E) (mode : ReshareMode)

omit [Field E] [Algebra Bit E] in
private theorem mapRun_party {α : Type} (p : PartyM hs C E RealSpec α) :
    mapRun impl (party (P := P) p) = party (mapParty impl p) :=
  mapRun_lift impl p

private theorem mapRun_instrExec (em : Option (Emulation C)) (instr : Instr P) :
    mapRun impl (instr.exec hash K mode em) =
      instr.exec (mapDkgHash (simulateQ impl) hash) K mode em := by
  cases instr with
  | input block select =>
    simp only [Instr.exec, mapRun_bind, mapRun_get, mapRun_party, mapParty_inputShares, mapRun_set]
  | and =>
    simp only [Instr.exec, mapRun_bind, mapRun_get, apply_ite (mapRun impl), mapRun_party,
      mapParty_run, mapRun_realRun_mult, mapRun_set]
  | out => simp only [Instr.exec, mapRun_bind, mapRun_get, mapRun_set]
  | rerand =>
    simp only [Instr.exec, mapRun_bind, mapRun_get, mapRun_party, mapParty_run,
      mapRun_realRun_rerand, mapRun_set]
  | check =>
    simp only [Instr.exec, mapRun_bind, mapRun_get, mapRun_party, mapParty_run, mapRun_checkViews,
      mapRun_set]
  | «open» store =>
    simp only [Instr.exec, mapRun_bind, mapRun_get, mapRun_party, mapParty_openRepHeld, mapRun_set]
  | «public» step =>
    simp only [Instr.exec, mapRun_bind, mapRun_get, mapRun_party, mapParty_localStep,
      simulateQ_publicImpl]
    congr 1
    funext s
    congr 1
    funext pub
    cases pub with
    | none => exact mapRun_failure impl
    | some pub => exact mapRun_set impl _

private theorem mapRun_programExec (em : Option (Emulation C)) :
    ∀ p : Program P, mapRun impl (p.exec hash K mode em) =
      p.exec (mapDkgHash (simulateQ impl) hash) K mode em
  | [] => mapRun_pure impl ()
  | instr :: p => by
    simp only [Program.exec, mapRun_bind, mapRun_instrExec, mapRun_programExec em p]

/-- The program of an operator commutes with the map of its local calls, for each list
program. -/
theorem mapParty_programParty {α : Type} (em : Option (Emulation C)) (p : Program P)
    (decode : P → Option α) (ctx : Context C) (pub : P) (session : ℕ) :
    mapParty impl (Program.party hash K mode em p decode ctx pub session) =
      Program.party (mapDkgHash (simulateQ impl) hash) K mode em p decode ctx pub session := by
  simp only [Program.party, ExecM.runFrom, mapParty_bind, (isMonadHom_mapParty impl).map_map,
    mapParty_run, mapRun_programExec]
  congr 1
  funext s
  cases decode s.pub with
  | none => exact mapParty_failure impl
  | some a => exact mapParty_pure impl a

end Exec

section Seed

/-- A computation on the coins only is fixed by a handler that fixes the coins. -/
theorem simulateQ_liftComp_coins
    (coins : ∀ n, impl (.inl n) = query (spec := unifSpec + hs') (.inl n)) {α : Type}
    (oa : ProbComp α) :
    simulateQ impl (liftComp oa (unifSpec + hs)) = liftComp oa (unifSpec + hs') := by
  rw [liftComp_def, liftComp_def]
  refine QueryImpl.simulateQ_simulateQ_eq_of_apply (fun n => ?_) _
  have e : ∀ {ι₀ : Type} {hs₀ : OracleSpec ι₀},
      (liftM (unifSpec.query n) : OracleComp (unifSpec + hs₀) _) =
        liftM ((unifSpec + hs₀).query (.inl n)) := rfl
  rw [e, e, simulateQ_query]
  simpa using coins n

private theorem simulateQ_deriveKeys (phase : Phase) (i : C.Party) (view : C.Party → Parts C) :
    simulateQ impl (deriveKeys hash phase i view) =
      deriveKeys (mapDkgHash (simulateQ impl) hash) phase i view := by
  simp only [deriveKeys, simulateQ_bind, simulateQ_pure, apply_ite (simulateQ impl),
    (simulateQ_isMonadHom impl).map_listMapM, Function.comp_def, apply_dite (simulateQ impl)]
  rfl

private theorem mapParty_commitRevealEcho (phase : Phase) (i : C.Party) (own : Parts C) :
    mapParty (E := E) (G := G) impl (commitRevealEcho hash phase i own) =
      commitRevealEcho (mapDkgHash (simulateQ impl) hash) phase i own := by
  simp only [commitRevealEcho, mapParty_bind, mapParty_localStep, mapParty_exchange,
    mapParty_require, mapParty_pure, (simulateQ_isMonadHom impl).map_listMapM, Function.comp_def,
    simulateQ_deriveKeys]
  rfl

/-- The seed generation of an operator commutes with the map of its local calls, when `impl`
fixes the coins. -/
theorem mapParty_seedGen (coins : ∀ n, impl (.inl n) = query (spec := unifSpec + hs') (.inl n))
    (i : C.Party) :
    mapParty (E := E) (G := G) impl (seedGen hash i) =
      seedGen (mapDkgHash (simulateQ impl) hash) i := by
  simp only [seedGen, seedGenWith, mapParty_bind, mapParty_localStep,
    simulateQ_liftComp_coins impl coins,
    mapParty_commitRevealEcho, mapParty_pure]

end Seed

end ThresholdLeanXmss.Mpc
