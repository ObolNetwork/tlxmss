module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.TableHidden
public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.TableNormal

/-!
# The adversary in the hidden-seed program

`encStream` answers the calls of the adversary in the world of the hidden-seed engine.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {C : Committee} {E : Type}

/-- The oracles of the hidden-seed program for a coalition. -/
abbrev EncSpec (D : Coalition C) := HashSpec.withDerivations (HonestPair D) HashOutput

section Encode

variable (D : Coalition C)

/-- A call of coins or of the byte oracle in the hidden-seed program. A setup input is a public
call, logged when the adversary makes it. Each other hash call reads the own table. -/
def encCall (logged : Bool) : QueryImpl SetupSpec (StateT (TableState C) (OracleComp (EncSpec D))) :=
  fun t => match t with
  | .inl n => StateT.lift (query (spec := EncSpec D) (.inl (.inl n)))
  | .inr input =>
      if ∃ q : SetupQuery C, setupBytes q = input then do
        let y : HashOutput ← StateT.lift (query (spec := EncSpec D) (.inl (.inr input)))
        if logged then modify fun s => { s with log := s.log ++ [(input, y)] }
        pure y
      else StateT.mk fun s => do
        let (y, table) ← (liftM ((HashSpec.randomOracle input).run s.table : ProbComp _) :
          OracleComp (EncSpec D) _)
        pure (y, { s with table := table })

/-- A call of the world with the stream oracle in the hidden-seed program. -/
def encStream (logged : Bool) :
    QueryImpl (unifSpec + StreamWorld HashSpec C) (StateT (TableState C) (OracleComp (EncSpec D))) :=
  fun t => match t with
  | .inl n => encCall D logged (.inl n)
  | .inr (.inl x) => encCall D logged (.inr x)
  | .inr (.inr x) => StateT.mk fun s => do
      let (y, streams) ← (liftM (((StreamInput C →ₒ Bit).randomOracle x).run s.streams : ProbComp
          _) : OracleComp (EncSpec D) _)
      pure (y, { s with streams := streams })

variable (hn : C.n ≤ 256)

/-- The real game runs a lifted probabilistic computation with no change of the cache. -/
private theorem run_simulateQ_realImpl_liftM (own : C.Party → Parts C) {α : Type} (oa : ProbComp α)
    (cache : HashSpec.QueryCache) :
    (simulateQ ((commitEncoding hn D).realImpl own) (liftM oa : OracleComp (EncSpec D) α)).run cache =
      (·, cache) <$> oa := by
  rw [SecretEncoding.realImpl, QueryImpl.simulateQ_compose, SecretEncoding.simulateQ_deriveImpl_liftM]
  exact simulateQ_romImpl_liftM_run oa cache

variable (aes : Aes)

/-- A stream call in the real hidden-seed game has the law of the corresponding forger call
with the setup table and the outer cache exchanged. -/
private theorem run_encStream_apply (own : C.Party → Parts C) (logged : Bool)
    (t : (unifSpec + StreamWorld HashSpec C).Domain) (s : TableState C) (c : HashSpec.QueryCache) :
    (simulateQ ((commitEncoding hn D).realImpl own)
        ((encStream D logged t).run { s with table := c })).run s.table =
      (fun z => ((z.1.1, { z.1.2 with table := z.2 }), z.1.2.table)) <$>
        (simulateQ HashSpec.romImpl (((byteWorld (C := C) aes).streamCall logged t).run s)).run c := by
  rcases t with n | x | x
  · simp [encStream, encCall, ForgerWorld.streamCall, byteWorld, byteCall, forwardCall]
    rw [SecretEncoding.realImpl_run_unif]
    simp [unifFwdImpl, Functor.map_map]
  · by_cases hset : ∃ q : SetupQuery C, setupBytes q = x
    · cases logged <;>
        simp [encStream, encCall, ForgerWorld.streamCall, byteWorld, byteCall, tableCall, hset,
          simulateQ_romImpl_liftM_run] <;>
        rw [SecretEncoding.realImpl_run_pub] <;> rfl
    · simp [encStream, encCall, ForgerWorld.streamCall, byteWorld, byteCall, forwardCall, hset,
        run_simulateQ_realImpl_liftM]
  · simp [encStream, ForgerWorld.streamCall, run_simulateQ_realImpl_liftM,
      simulateQ_romImpl_liftM_run]

/-- The run of a computation with `encStream` in the real game of `commitEncoding` is its run
with the calls of the forger in the random oracle, with the setup table and the outer cache
in exchanged places. -/
theorem run_simulateQ_encStream (own : C.Party → Parts C) (logged : Bool) {α : Type}
    (oa : OracleComp (unifSpec + StreamWorld HashSpec C) α) (s : TableState C)
    (c : HashSpec.QueryCache) :
    (simulateQ ((commitEncoding hn D).realImpl own)
        ((simulateQ (encStream D logged) oa).run { s with table := c })).run s.table =
      (fun z => ((z.1.1, { z.1.2 with table := z.2 }), z.1.2.table)) <$>
        (simulateQ HashSpec.romImpl
          ((simulateQ ((byteWorld (C := C) aes).streamCall logged) oa).run s)).run c := by
  induction oa using OracleComp.inductionOn generalizing s c with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    rw [run_encStream_apply D hn aes own logged t s c, bind_map_left]
    refine bind_congr fun z => ?_
    exact ih z.1.1 z.1.2 z.2

end Encode

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing
