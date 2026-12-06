module

public import ThresholdLeanXmssDkg.Proofs.Mpc.CeremonyGames.Ideal

/-!
# The hop of the streams

The byte oracle answers a stream by AES under the hash of its key.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.SufCma (runIn)
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

variable {C : Committee}

/-! ## Two handlers as one handler -/

section Fuse

variable {ι κ : Type} {spec : OracleSpec ι} {spec₂ : OracleSpec κ} {σ τ : Type}

/-- One handler into a state over the oracles of an outer handler, as one handler on both
states. -/
private def streamFuse (inner : QueryImpl spec (StateT σ (OracleComp spec₂)))
    (outer : QueryImpl spec₂ (StateT τ ProbComp)) : QueryImpl spec (StateT (σ × τ) ProbComp) :=
  fun q => StateT.mk fun st =>
    (fun r => (r.1.1, (r.1.2, r.2))) <$> (simulateQ outer ((inner q).run st.1)).run st.2

private theorem run_simulateQ_streamFuse (inner : QueryImpl spec (StateT σ (OracleComp spec₂)))
    (outer : QueryImpl spec₂ (StateT τ ProbComp)) {α : Type} (oa : OracleComp spec α) (s : σ)
    (t : τ) :
    (simulateQ outer ((simulateQ inner oa).run s)).run t =
      (fun r => ((r.1, r.2.1), r.2.2)) <$> (simulateQ (streamFuse inner outer) oa).run (s, t) := by
  induction oa using OracleComp.inductionOn generalizing s t with
  | pure a => simp
  | query_bind q k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map, StateT.run_bind, map_bind]
    simp only [streamFuse, StateT.run_mk, bind_map_left]
    exact bind_congr fun r => ih r.1.1 r.1.2 r.2

end Fuse

/-! ## The byte oracle as a handler of the stream oracle -/

/-- **Byte stream oracle.** AES evaluates each stream under the hash of its key. The key name does
not enter the hash input. -/
def byteStreamImpl (aes : Aes) :
    QueryImpl (unifSpec + StreamWorld HashSpec C) (OracleComp (unifSpec + HashSpec)) := fun t =>
  match t with
  | .inl n => query (spec := unifSpec + HashSpec) (.inl n)
  | .inr (.inl x) => query (spec := unifSpec + HashSpec) (.inr x)
  | .inr (.inr x) => (romHash C aes).stream x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2

/-- Against `hiddenStreams`, the reduction uses an independent uniform AES key for each pair of
key name and key value. -/
def keyedAccepts (aes : Aes) (cache : HashSpec.QueryCache)
    (hidden : OracleComp (unifSpec + StreamWorld HashSpec C) Bool) : ℝ :=
  (Pr{let b ← (hiddenStreams (C := C) aes).prfRealExperiment (prgReduction cache hidden)}[b =
    true]).toReal

/-- The gap of a game on the byte oracle to the game with an own AES key for each pair of a key
name and a key value. -/
def keyGap (aes : Aes) (cache : HashSpec.QueryCache) (byte : OracleComp (unifSpec + HashSpec) Bool)
    (hidden : OracleComp (unifSpec + StreamWorld HashSpec C) Bool) : ℝ :=
  |accepts cache byte - keyedAccepts aes cache hidden|

/-- Against a random function, `prgReduction` accepts with the probability of its game in the
world with the hidden streams. -/
theorem prfIdealExperiment_prgReduction (cache : HashSpec.QueryCache)
    (hidden : OracleComp (unifSpec + StreamWorld HashSpec C) Bool) :
    PRFScheme.prfIdealExperiment (prgReduction cache hidden) =
      (simulateQ worldImpl hidden).run' (cache, ∅) := by
  unfold PRFScheme.prfIdealExperiment prgReduction
  simp only [StateT.run'_eq, simulateQ_map, StateT.run_map, run_simulateQ_streamFuse,
    Functor.map_map]
  have hl : ∀ {β : Type} (ob : ProbComp β), simulateQ PRFScheme.prfIdealQueryImpl
      (liftM ob : OracleComp (StreamSpec C) β) = liftM ob := fun ob =>
    PRFScheme.simulateQ_prfIdealQueryImpl_liftComp ob
  rw [show streamFuse _ PRFScheme.prfIdealQueryImpl = worldImpl from ?_]
  funext t
  rcases t with n | x | x
  all_goals simp only [streamFuse, worldImpl]
  all_goals congr 1
  all_goals funext st
  all_goals simp [hl, Functor.map_map, StateT.run_bind]

/-- Giving each name and value its own AES key changes acceptance from the hidden-stream game by
at most the PRF advantage of `prgReduction`. -/
private theorem abs_keyedAccepts_sub_streamAccepts_le (aes : Aes) (cache : HashSpec.QueryCache)
    (hidden : OracleComp (unifSpec + StreamWorld HashSpec C) Bool) :
    |keyedAccepts aes cache hidden - streamAccepts cache hidden| ≤
      (PRFScheme.prfAdvantage (hiddenStreams (C := C) aes) (prgReduction cache hidden)).toReal := by
  rw [streamAccepts_eq_world, ← prfIdealExperiment_prgReduction, keyedAccepts,
    PRFScheme.prfAdvantage, MeasureTheory.Measure.boolDist, ← prEvent_eq_evalDist_singleton,
    ← prEvent_eq_evalDist_singleton, ENNReal.absDiff_toReal (prEvent_ne_top _) (prEvent_ne_top _)]

/-- The key gap and the PRF advantage of `prgReduction` together bound the stream gap. -/
private theorem streamGap_le_keyGap_add (aes : Aes) (cache : HashSpec.QueryCache)
    (byte : OracleComp (unifSpec + HashSpec) Bool)
    (hidden : OracleComp (unifSpec + StreamWorld HashSpec C) Bool) :
    streamGap cache byte hidden ≤ keyGap aes cache byte hidden +
      (PRFScheme.prfAdvantage (hiddenStreams (C := C) aes) (prgReduction cache hidden)).toReal := by
  have h := abs_keyedAccepts_sub_streamAccepts_le aes cache hidden
  have h' := abs_sub_le (accepts cache byte) (keyedAccepts aes cache hidden)
    (streamAccepts cache hidden)
  unfold streamGap keyGap
  linarith

/-- The stream gap of a game in the form `game h` is at most its key gap and `streamAdvantage`. -/
theorem streamGap_le_keyGap_add_streamAdvantage (aes : Aes) (cache : HashSpec.QueryCache)
    (D : Coalition C) (byte : OracleComp (unifSpec + HashSpec) Bool)
    (game : Hash C (OracleComp (unifSpec + StreamWorld HashSpec C)) →
      OracleComp (unifSpec + StreamWorld HashSpec C) Bool) :
    streamGap cache byte (game (hiddenHash (romHash C aes) D)) ≤
      keyGap aes cache byte (game (hiddenHash (romHash C aes) D)) +
        streamAdvantage aes (romHash C aes) cache D game :=
  streamGap_le_keyGap_add aes cache byte _

end ThresholdLeanXmss.Mpc
