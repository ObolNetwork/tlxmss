module

public import ThresholdLeanXmssTest.Dkg.TablePaths

/-!
# A singleton vote with an available value

The operator computes its hash, broadcasts it to itself, and accepts its only vote.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing.QueryCount

open ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg EthLib.Cryptography EthLib.Cryptography.Xmss
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

variable {ι κ σ E : Type} {hs : OracleSpec ι} {gs : OracleSpec κ}
    {c : (unifSpec + hs).Domain → ℕ} {d : κ → ℕ}
    (ro : Roles hs (StateT σ (OracleComp gs))) (hon : HonestTracks c d ro)
    (net : NetAdversary hs single E)
    (free : ∀ state sent s, ExactCalls d ((ro.adversary (net.round state sent)).run s) 0)

include hon free in
theorem vote_single (s : σ) (state : net.State)
    (votes : single.Party → Option (OracleComp (unifSpec + hs) Seed))
    (v : OracleComp (unifSpec + hs) Seed) (hv : votes onlyOperator = some v)
    (n : ℕ) (hc : ExactCalls c v n) :
    Tracks d ((voteRound ro noCoalition net state votes).run s) fun z k => z.1.2 = true ∧ k=n := by
  have live (x : Seed) (sent : single.Party → single.Party → Option (Msg E)) :
      decision (broadcast noCoalition (fun _ => Msg.hashes [x]) sent) = true := by
    unfold decision
    apply decide_eq_true
    refine ⟨Msg.hashes [x], ?_⟩
    constructor
    · intro h
      cases h
    · intro j
      rfl
  simp only [voteRound, sequence_single, hv, noCoalition, Finset.notMem_empty, ite_false, StateT.run_bind,
    StateT.run_pure, bind_assoc, pure_bind]
  have hvote : Tracks c ((fun h => Msg.hashes [h] : Seed → Msg E) <$> v)
      (fun m k => (∃ x, m = Msg.hashes [x]) ∧ k=n) := by
    rw [map_eq_bind_pure_comp]
    refine Tracks.bind hc ?_
    intro a k hk
    exact tracks_pure _ ⟨⟨_,rfl⟩,(Nat.add_zero _).trans hk⟩
  refine Tracks.bind (hon _ _ hvote s) ?_
  rintro ⟨_,s'⟩ _ ⟨⟨x,rfl⟩,rfl⟩
  refine Tracks.bind (free _ _ s') ?_
  rintro ⟨⟨st,sent⟩,u⟩ _ rfl
  exact tracks_pure _ ⟨live x sent, by simp⟩

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing.QueryCount
