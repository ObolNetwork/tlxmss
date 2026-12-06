module

public import ThresholdLeanXmssDkg.Proofs.ForgeryGame
public import ThresholdLeanXmssDkg.Mpc.Coalition

/-!
# PRF advantage of hidden streams

Following CDI05, the game separates streams under keys that the coalition lacks. The reduction
charges their replacement to the multi-key PRF advantage of AES-128.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.SufCma (Model runIn)
open OracleComp OracleSpec ENNReal

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}

/-- A PRSS key that the coalition does not know, namely the key of a term with no corrupt holder or
of a pair of honest operators. -/
def Hidden (D : Coalition C) : KeyName C → Prop
  | .parameter => False
  | .term T => ¬ KnownTo D.1 T
  | .pair p => p.1.1 ∉ D.1 ∧ p.1.2 ∉ D.1

/-- An input of a stream, namely the name and the value of its key and the position `(rho, idx,
position)`. -/
abbrev StreamInput (C : Committee) := (KeyName C × Seed) × ℕ × ℕ × ℕ

/-- The PRF oracle of the streams under the hidden keys. -/
abbrev StreamSpec (C : Committee) := PRFScheme.PRFOracleSpec (StreamInput C) Bit

/-- The hash oracles of a world, and the oracle of the streams under the hidden keys. -/
abbrev StreamWorld (hs : OracleSpec ι) (C : Committee) := hs + (StreamInput C →ₒ Bit)

/-- A computation on coins and the hash oracles, in the world with the stream oracle. -/
def liftStreams {α : Type} (oa : OracleComp (unifSpec + hs) α) : OracleComp
    (unifSpec + StreamWorld hs C) α :=
  simulateQ (fun t => match t with
    | .inl n => query (spec := unifSpec + StreamWorld hs C) (.inl n)
    | .inr x => query (spec := unifSpec + StreamWorld hs C) (.inr (.inl x))) oa

/-- Lifting a computation to the stream world preserves a query restriction whenever the
coin and hash injections preserve it. -/
theorem allQueries_liftStreams {α : Type} {P : (unifSpec + hs).Domain → Prop}
    {Q : (unifSpec + StreamWorld hs C).Domain → Prop} {oa : OracleComp (unifSpec + hs) α}
    (h : AllQueriesSatisfy oa P) (coin : ∀ n, P (.inl n) → Q (.inl n))
    (hash : ∀ x, P (.inr x) → Q (.inr (.inl x))) :
    AllQueriesSatisfy (liftStreams oa) Q := by
  unfold liftStreams
  refine h.simulateQ fun t ht => ?_
  cases t with
  | inl n => exact (allQueriesSatisfy_query_iff _ _).2 (coin n ht)
  | inr x => exact (allQueriesSatisfy_query_iff _ _).2 (hash x ht)

/-- The hash calls of the honest operators with each stream under a hidden key from the stream
oracle (CDI05). -/
def hiddenHash (real : Hash C (OracleComp (unifSpec + hs))) (D : Coalition C) :
    Hash C (OracleComp (unifSpec + StreamWorld hs C)) :=
  { lanes := fun input => liftStreams (real.lanes input)
    prf := fun seed x => liftStreams (real.prf seed x)
    mask := fun key x message J => liftStreams (real.mask key x message J)
    commit := fun phase i j reveal => liftStreams (real.commit phase i j reveal)
    derive := fun phase kind parts => liftStreams (real.derive phase kind parts)
    sharedKeys := fun phase keys => liftStreams (real.sharedKeys phase keys)
    copy := fun values => liftStreams (real.copy values)
    history := fun values => liftStreams (real.history values)
    digest := fun salt history => liftStreams (real.digest salt history)
    coinKey := fun tag label values => liftStreams (real.coinKey tag label values)
    expand := fun key index => liftStreams (real.expand key index)
    voteSeed := fun publicParam => liftStreams (real.voteSeed publicParam)
    voteTop := fun leaves root => liftStreams (real.voteTop leaves root)
    voteBottom := fun b tree => liftStreams (real.voteBottom b tree)
    stream := fun name key ρ idx position => open Classical in
      if Hidden D name then
        query (spec := unifSpec + StreamWorld hs C) (.inr (.inr ((name, key), ρ, idx, position)))
      else liftStreams (real.stream name key ρ idx position) }

/-- The public parameter, committee terms and operator pairs enumerate all key names. -/
instance : Fintype (KeyName C) :=
  Fintype.ofEquiv (Unit ⊕ C.Term ⊕ C.Pair)
    ⟨fun | .inl () => .parameter | .inr (.inl T) => .term T | .inr (.inr p) => .pair p,
     fun | .parameter => .inl () | .term T => .inr (.inl T) | .pair p => .inr (.inr p),
     fun x => by rcases x with u | T | p <;> rfl, fun x => by cases x <;> rfl⟩

/-- The four lanes of a seed give a finite set of seed values. -/
instance : Fintype Seed := Fintype.ofEquiv _ EthLib.Cryptography.Hash.Keccak.lanes4Equiv.symm

/-- Each hidden key name and value pair selects an independent AES key. -/
def hiddenStreams (aes : Aes) : PRFScheme (KeyName C × Seed → BitVec 128) (StreamInput C) Bit where
  keygen := $ᵗ (KeyName C × Seed → BitVec 128)
  eval keys input := aes.eval (keys input.1) input.2

/-- The reduction to `hiddenStreams`.
It runs a game of the stream world with the hash oracles lazy from `cache`, and each query to
the stream oracle goes to the PRF oracle. -/
def prgReduction [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] (cache : hs.QueryCache)
    (game : OracleComp (unifSpec + StreamWorld hs C) Bool) : PRFScheme.PRFAdversary
        (StreamInput C) Bit :=
  let impl : QueryImpl (unifSpec + StreamWorld hs C) (StateT hs.QueryCache (OracleComp
      (StreamSpec C))) :=
    fun t => match t with
      | .inl n => StateT.lift (query (spec := StreamSpec C) (.inl n))
      | .inr (.inl x) => StateT.mk fun cache =>
          liftComp ((hs.randomOracle x).run cache) (StreamSpec C)
      | .inr (.inr s) => StateT.lift (query (spec := StreamSpec C) (.inr s))
  (simulateQ impl game).run' cache

/-- The multi-key PRF advantage of AES-128 under the keys that `D` lacks, on a game that takes the
hash calls of its honest operators. -/
def streamAdvantage [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] (aes : Aes)
    (real : Hash C (OracleComp (unifSpec + hs))) (cache : hs.QueryCache) (D : Coalition C)
    (game : Hash C (OracleComp (unifSpec + StreamWorld hs C)) → OracleComp
        (unifSpec + StreamWorld hs C) Bool) : ℝ :=
  (PRFScheme.prfAdvantage (hiddenStreams aes) (prgReduction cache (game
      (hiddenHash real D)))).toReal

end ThresholdLeanXmss.Dkg
