module

public import ThresholdLeanXmssDkg.Proofs.Mpc.ProgramRules

/-!
# Replay of hash-based streams

After a stream of the random-oracle hash runs, its hash inputs are cached and a second read
returns the same bit.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open OracleComp OracleSpec

variable {ι : Type} {hs : OracleSpec ι} {C : Committee}

variable (hs) (C) in
/-- Each stream of the hash calls only the hash oracles. -/
private def StreamOnly (hash : Hash C (OracleComp (unifSpec + hs))) : Prop :=
  ∀ name key ρ idx position, AllQueriesSatisfy (hash.stream name key ρ idx position) (IsHashOnly hs)

/-- Each stream of the hash of the closed claims is one query of the byte oracle. -/
private theorem romHash_streamOnly (aes : Aes) : StreamOnly HashSpec C (romHash C aes) := by
  intro name key ρ idx position
  rw [romHash_stream_eq]
  exact allQueries_map _ ((allQueriesSatisfy_query_iff _ _).2 trivial)

/-- Each stream of the hash of the closed claims reads only cached values after it runs. -/
theorem romHash_streamsSettle (aes : Aes) :
    StreamsSettle HashSpec C (romHash C aes) := fun name key ρ idx position w z h =>
  (replays_of_allQueries (allQueries_liftStreams (romHash_streamOnly aes name key ρ idx position))
    w z h).2

end ThresholdLeanXmss.Mpc
