module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.CommitmentWrites

/-!
# Counted calls before the vote

Each of the three seed rounds appends at most its adversary hash budget to the log.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing.Commitments

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal
attribute [local instance] Classical.propDecidable
variable {C : Committee} {E α β : Type}

/-- **Log growth bound** on the entries that a computation adds in any run. -/
def Length (m : SetupM C α) (k : ℕ) : Prop :=
  ∀ s, ∀ z ∈ support (m.run s), z.2.log.length ≤ s.log.length + k

private theorem pure_len (a : α) (k : ℕ) : Length (C := C) (pure a) k := by
  intro s z hz
  simpa [StateT.run_pure] using (show z = (a,s) by simpa using hz) ▸ Nat.le_add_right s.log.length k

private theorem bind_len {m : SetupM C α} {f : α → SetupM C β} {k l : ℕ} (hm : Length m k)
    (hf : ∀ a, Length (f a) l) : Length (m >>= f) (k+l) := by
  intro s z hz
  rw [StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨w,hw,hz⟩ := hz
  exact (hf _ _ z hz).trans (by have := hm _ w hw; omega)

private theorem bind_zero {m : SetupM C α} {f : α → SetupM C β} {k : ℕ} (hm : Length m k)
    (hf : ∀ a, Length (f a) 0) : Length (m >>= f) k := by simpa using bind_len hm hf

private theorem seq_len : ∀ {n : ℕ} (f : Fin n → SetupM C α), (∀ i, Length (f i) 0) →
    Length (OverPermutation.sequenceFin f) 0
  | 0, _, _ => pure_len _ _
  | _+1, _, h => bind_zero (h 0) fun _ => bind_zero (seq_len _ (fun i => h i.succ)) fun _ =>
    pure_len _ _

private theorem list_len {γ : Type} (f : γ → SetupM C α) (h : ∀ i, Length (f i) 0) :
    ∀ l : List γ, Length (l.mapM f) 0
  | [] => pure_len _ _
  | i::l => by
    rw [List.mapM_cons]
    exact bind_zero (h i) fun _ => bind_zero (list_len f h l) fun _ => pure_len _ _

private theorem lift_len (m : OracleComp SetupSpec α) (k : ℕ) : Length (C := C) (StateT.lift m) k := by
  intro s z hz
  have he := StateT.PreservesInv.lift' m (fun u : TableState C => u.log = s.log) s rfl z hz
  rw [he]
  omega

private def counted (l : Bool) (t : (unifSpec + StreamWorld HashSpec C).Domain) :=
  l = true ∧ CoupleOpenTargetQuery (fun _ => True) t

private theorem stream_len (aes : Aes) (l : Bool) (t : (unifSpec + StreamWorld HashSpec C).Domain) :
    Length ((byteWorld (C := C) aes).streamCall l t) (if counted l t then 1 else 0) := by
  rcases t with n | x | x
  · exact lift_len _ _
  · change Length (byteCall l (.inr x) : SetupM C _) _
    by_cases hx : ∃ q : SetupQuery C, setupBytes q = x
    · intro s z hz
      rw [(coupleOpen_byteCall_support l x hx s z hz).2.2]
      cases l <;> simp [counted, CoupleOpenTargetQuery]
    · simp only [byteCall, hx, ite_false]
      exact lift_len _ _
  · intro s z hz
    simp only [ForgerWorld.streamCall, StateT.run_mk, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨w,_,rfl⟩ := hz
    exact Nat.le_add_right _ _

private theorem sim_len (aes : Aes) (l : Bool) (m : OracleComp (unifSpec + StreamWorld HashSpec C) α)
    (k : ℕ) (hm : IsQueryBoundP m (counted l) k) :
    Length (simulateQ ((byteWorld (C := C) aes).streamCall l) m) k := by
  induction m using OracleComp.inductionOn generalizing k with
  | pure a => exact pure_len _ _
  | query_bind t k' ih =>
    rw [isQueryBoundP_query_bind_iff] at hm
    rw [simulateQ_bind, simulateQ_spec_query]
    by_cases ht : counted l t
    · have hpos := hm.1.resolve_left (not_not.2 ht)
      simpa only [ht, ite_true, Nat.add_sub_of_le hpos] using bind_len (stream_len aes l t)
        (fun u => ih u _ (hm.2 u))
    · simpa only [ht, ite_false, zero_add] using bind_len (stream_len aes l t) (fun u => ih u _ (hm.2 u))

private theorem hon_len (aes : Aes) (m : OracleComp (unifSpec + StreamWorld HashSpec C) α) :
    Length ((byteWorld (C := C) aes).roles.honest m) 0 := by
  apply sim_len
  induction m using OracleComp.inductionOn with
  | pure => apply isQueryBoundP_pure
  | query_bind t _ ih =>
    rw [isQueryBoundP_query_bind_iff]
    simpa [counted] using ih

private theorem adv_len (aes : Aes) (m : OracleComp (unifSpec + HashSpec) α) (k : ℕ)
    (hm : IsQueryBoundP m (IsNetHash HashSpec) k) :
    Length ((byteWorld (C := C) aes).roles.adversary (liftStreams m)) k := by
  apply sim_len
  exact OracleComp.IsQueryBoundP.of_imp (fun _ ht => ht.2) (coupleOpen_isQueryBoundP_liftStreams_target _ _ _ hm)

variable (aes : Aes) (D : Coalition C)

private theorem step_len (A : NetAdversary HashSpec C E) (k : ℕ)
    (hk : ∀ st msg, IsQueryBoundP (A.round st msg) (IsNetHash HashSpec) k)
    (st : A.State) (steps : C.Party → LocalStep C E) :
    Length (stepRound (byteWorld (C := C) aes).roles D (liftNet A) st steps) k := by
  unfold stepRound
  refine bind_zero (adv_len aes _ k (hk _ _)) fun _ =>
    bind_zero (seq_len _ fun i => ?_) fun _ => pure_len _ _
  split
  · exact pure_len _ _
  · split_ifs
    · exact pure_len _ _
    · exact hon_len aes _
  · exact pure_len _ _

private theorem exec_len (A : NetAdversary HashSpec C E) (k : ℕ)
    (hk : ∀ st msg, IsQueryBoundP (A.round st msg) (IsNetHash HashSpec) k) :
    ∀ (n : ℕ) (st : A.State) (steps : C.Party → LocalStep C E),
    Length (executeRounds (byteWorld (C := C) aes).roles D (liftNet A) n st steps) (n*k)
  | 0, _, _ => pure_len _ _
  | n+1, st, steps => by
    simp only [executeRounds]
    split_ifs
    · exact pure_len _ _
    · simpa only [Nat.succ_mul, Nat.add_comm k] using bind_len (step_len aes D A k hk st steps)
        (fun z => exec_len A k hk n z.1 z.2.1)

/-- The startup budget and one round budget for each commit, reveal and echo exchange bound log
growth. -/
theorem experiment_length (erase : Bool) (A : NetAdversary HashSpec C E) (start step : ℕ)
    (hstart : IsQueryBoundP A.start (IsNetHash HashSpec) start)
    (hr : ∀ st msg, IsQueryBoundP (A.round st msg) (IsNetHash HashSpec) step)
    (param : PublicParam) (coalition : C.Party → Option (Tsig.Keys C)) :
    Length (experiment aes D erase (liftNet A) param coalition) (start + 3*step) := by
  unfold experiment
  refine bind_len (adv_len aes _ _ hstart) fun st => ?_
  rw [← Nat.zero_add (3*step)]
  refine bind_len (hon_len aes _) fun parts => ?_
  rw [← Nat.zero_add (3*step)]
  refine bind_len ?_ fun steps => ?_
  · unfold initial
    refine seq_len _ fun i => ?_
    split_ifs
    · exact pure_len _ _
    · refine bind_zero (list_len _ (fun j => ?_) _) fun _ => pure_len _ _
      split_ifs
      · exact pure_len _ _
      · rw [← honest_commit_eq D aes]
        exact hon_len aes _
  · unfold tail
    have he : 3 * step = step + (setupRounds-1) * step := by change 3*step = step+2*step; omega
    rw [he]
    refine bind_len (step_len aes D A _ hr _ _) fun z => ?_
    rw [← Nat.zero_add ((setupRounds-1)*step)]
    refine bind_len ?_ fun log => ?_
    · intro s z hz
      simp [readLog] at hz
      simp [hz]
    · rw [← Nat.zero_add ((setupRounds-1)*step)]
      refine bind_len (hon_len aes _) fun high => ?_
      rw [← Nat.zero_add ((setupRounds-1)*step)]
      refine bind_len ?_ fun _ => bind_zero (exec_len aes D A _ hr _ _ _) fun _ => pure_len _ _
      intro s w hw
      simp only [StateT.run_modify, support_pure, Set.mem_singleton_iff] at hw
      subst w
      simp only [Nat.add_zero]
      apply le_of_eq
      exact congrArg List.length (program_commit aes D param coalition (Tsig.lanes4 high)
        (fun i j => if j ∈ D.1 then logView log z.2.2 i j else parts j) s).1

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing.Commitments
