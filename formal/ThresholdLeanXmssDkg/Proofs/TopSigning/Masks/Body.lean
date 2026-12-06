module

public import ThresholdLeanXmssDkg.Proofs.TopSigning.Masks.Run

/-! # Replay of the complete flag body on the permuted table -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Dkg.TreeGeneration.TopMask

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec TopParts
open ThresholdLeanXmss.Reduction.MapMonad (mapM_map_monad)
attribute [local instance] Classical.propDecidable
attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} {D : Coalition C} (E : Tables D) (f : Cell D → HashOutput)

private theorem lower_lift {β : Type} (x : ProbComp β) :
    simulateQ (lower E f) (liftM x : OracleComp (DeriveOverSpec (TopX C D)) β) = liftM x := by
  rw [QueryImpl.simulateQ_liftM_eq_of_query _ (fun t => liftM (unifSpec.query t)) fun _ => ?_]
  · rfl
  · simp [lower]
    rfl

private def forgerHash (E : Tables D) : QueryImpl (unifSpec + HashSpec) (OracleComp Recorded)
  | .inl n => query (spec := Recorded) (.inl n)
  | .inr b => byteRead E.charged E.bytes b

private theorem lower_forger : (fun t => simulateQ (lower E f) (forgerOver t)) = forgerHash E := by
  funext t
  rcases t with n | b <;> simp [forgerOver,lower,QueryImpl.compose,deriveOverImpl,deriveRestrictImpl,record,forgerHash]

private theorem lazy_map (s : Tsig.SignerState C) (i : C.Party) (J : C.Quorum) (b t x) :
    simulateQ (lower E f) (lazyPart (namedOver D E.u) D s i J b t x) =
      lazyPart (markedHash E f) D s i J b t x := by
  unfold lazyPart
  split
  · split
    · simp only [simulateQ_bind,simulateQ_pure,dealerTarget_map,coalitionParts_map (simulateQ _) (simulateQ_pure _)
        (simulateQ_bind _),mapM_map_monad (simulateQ _) (simulateQ_pure _) (simulateQ_bind _)]
      rfl
    · rfl
  · simp

private theorem real_map (B : TopForger HashSpec C) (P : BitVec 128) (priv : SeedPriv C) :
    simulateQ (lower E f) (realCallBody (namedOver D E.u) D forgerOver B P priv.term priv.pair) =
      realCallBody (markedHash E f) D (forgerHash E) B P priv.term priv.pair := by
  simp only [realCallBody,flagCallBodyOver_map,lower_forger,simulateQ_bind,simulateQ_pure,
    dealerTree_map (simulateQ _) (simulateQ_pure _) (simulateQ_bind _),samplePads_map _ (lower_lift E f),
    topFlagAnswerOver_map,realTopPart_map,realTopSearch_map]
  rfl

private theorem lazy_body_map (B : TopForger HashSpec C) (P : BitVec 128) (priv : SeedPriv C) :
    simulateQ (lower E f) (lazyCallBody (namedOver D E.u) D forgerOver B P priv.term priv.pair) =
      lazyCallBody (markedHash E f) D (forgerHash E) B P priv.term priv.pair := by
  simp only [lazyCallBody,flagCallBodyOver_map,lower_forger,simulateQ_bind,simulateQ_pure,
    dealerTree_map (simulateQ _) (simulateQ_pure _) (simulateQ_bind _),samplePads_map _ (lower_lift E f),
    topFlagAnswerOver_map,lazy_map,realTopSearch_map]
  rfl

variable (out : Outside D) (P : BitVec 128) (priv : SeedPriv C)

/-- The dealer from the public parameter and private keys with its mask columns set to zero. -/
def dealer : Tsig.Dealer C := ⟨Tsig.lanes2 P,priv.term,priv.pair,
  (Tsig.topTree (valueHash E (assemble D out (fun _ => 0))) (Tsig.lanes2 P) priv.term).run⟩

/-- The bottom roots at the fixed table, with a default root for a failed build. -/
def roots (d : Tsig.Dealer C) : Roots := fun b =>
  (((Tsig.bottomTree (valueHash E (assemble D out (fun _ => 0))) d.publicParam d.seeds d.top b).run).map
    Tsig.BottomTree.root).getD ⟨0,0⟩

private theorem builds (d : Tsig.Dealer C) (cols : Columns (Slot D)) :
    Builds (markedHash E (assemble D out cols)) d (roots E out d) := by
  intro b t ht
  have eqn := bottom_answers E (assemble D out cols) d b (some t) ht
  rw [(value_agree E out cols (fun _ => 0)).tree d b] at eqn
  change some t = (Tsig.bottomTree (valueHash E (assemble D out (fun _ => 0))) d.publicParam d.seeds d.top b).run at eqn
  simp only [roots,← eqn,Option.map_some,Option.getD_some]

/-- Permuting the mask columns makes the real and lazy parts give the same forger run and log.
-/
theorem body_eq (hn : C.n ≤ 32) {w : SeedPriv C} (hc : E.charged = topDset D w)
    (hu : TopPlaceholders D w E.u) (B : TopForger HashSpec C) (cols : Columns (Slot D)) :
    let v := mergePriv D w (placePriv D E.u)
    let d := dealer E out P v
    let g := permuted E d out (roots E out d) cols
    simulateQ (lower E (assemble D out cols)) (realCallBody (namedOver D E.u) D forgerOver B P v.term v.pair) =
      simulateQ (lower E (assemble D out g)) (lazyCallBody (namedOver D E.u) D forgerOver B P v.term v.pair) := by
  intro v d g
  rw [real_map,lazy_body_map]
  let f := assemble D out cols
  have ag := marked_agree E out cols g
  unfold realCallBody lazyCallBody flagCallBodyOver
  simp only [← ag.top,← ag.dealerTree]
  apply bind_congr_of_forall_mem_support
  intro top ht
  have top_eqn := top_answers E f (Tsig.lanes2 P) v.term top ht
  rw [(value_agree E out cols (fun _ => 0)).top] at top_eqn
  apply congrArg (· >>= _)
  apply run_eq ag (builds E out d cols) _ _ _ _ _ _ _ _
  · exact ⟨congrArg (fun t => Tsig.Dealer.mk (Tsig.lanes2 P) v.term v.pair t) top_eqn, by simp⟩
  · exact part_eq hn hc hu d rfl rfl out cols (roots E out d)

end ThresholdLeanXmss.Dkg.TreeGeneration.TopMask
