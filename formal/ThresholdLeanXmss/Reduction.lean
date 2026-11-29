import ThresholdLeanXmss.Games

/-!
# The reduction of the security of the setup

`dkgReduction` turns an adversary of `dkgTsigGame` into a forger of `tsigGame`, as the proofs of
Lemmas 3 to 5 of Gurkan and others build one. It plays the honest operators with an own table for
the domains of `H` that only the setup uses. The dealer gives it only the seeds of the coalition, and
it samples its own emulated seeds.
-/

set_option autoImplicit false

open OracleComp OracleSpec HashSig LeanXmss

noncomputable section

namespace ThresholdLeanXmss

attribute [local instance] Classical.propDecidable

variable {C : Committee} {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

/-- A party, which exists because `n ≥ 1`. -/
def firstParty (C : Committee) : C.Party := ⟨0, by have := C.one_le_t; unfold Committee.n; omega⟩

variable (K : Constants C E) (circuits : Circuits) (settings : Settings) (runLimit : ℕ)
  (aes : Aes) (D : C.Coalition)

/-! ## The own table of the setup domains -/

/-- An input of `H` in a domain that only the setup uses. -/
def isSetupQuery : Query C → Bool
  | .hash _ => false
  | .prf .. => false
  | .mask .. => false
  | _ => true

/-- One step of the own table. `H` is a lazy random oracle, and `PRG` is AES under the table value
of `.streamKey key`. -/
def privateStep (aes : Aes) : QueryImpl (RoSpec C) (StateT (HashCache C) ProbComp) :=
  (Query C →ₒ HashOutput).randomOracle + fun (x : PrgInput C) => do
    let derived ← (Query C →ₒ HashOutput).randomOracle (.streamKey x.2.1)
    pure (aes.eval (truncateHash derived) x.2.2)

/-- A log of the `H` calls of the adversary. -/
abbrev CallLog (C : Committee) := List (Query C × HashOutput)

/-- The cache of the ideal streams under the hidden keys. -/
abbrev StreamCache (C : Committee) := (PrgInput C →ₒ Bit).QueryCache

/-- The state of the forger, namely its own table, the ideal streams under the keys that the
coalition lacks, and the log of the adversary. -/
structure TableState (C : Committee) where
  table : HashCache C
  streams : StreamCache C
  log : CallLog C

/-- The monad of the forger, on the oracles of `tsigGame`. -/
abbrev TableM (C : Committee) := StateT (TableState C) (OracleComp (LocalSpec C + TsigSpec C))

/-- A query to the oracles of `tsigGame`. -/
def forward (t : (LocalSpec C + TsigSpec C).Domain) : TableM C ((LocalSpec C + TsigSpec C).Range t) :=
  liftM (OracleComp.lift (OracleSpec.query (spec := LocalSpec C + TsigSpec C) t))

/-- A query to the signing oracles of `tsigGame`. -/
def tsigCall (q : TsigQuery C) : TableM C (TsigSpec C q) := forward (.inr q)

/-- One step of the own table on private coins. -/
def tableCall (x : (RoSpec C).Domain) : TableM C ((RoSpec C).Range x) :=
  StateT.mk fun s => do
    let (y, table) ← liftComp ((privateStep aes x).run s.table) (LocalSpec C + TsigSpec C)
    pure (y, { s with table := table })

/-- A call of the adversary. A call of `H` in a setup domain goes to the own table and to the log
(CDG+18, Section 3), and each other call of `H` goes to `tsigGame`. -/
def adversaryCall : QueryImpl (LocalSpec C) (TableM C) := fun t =>
  match t with
  | .inl n => forward (.inl (.inl n))
  | .inr (.inl q) =>
      if isSetupQuery q then do
        let y : HashOutput ← tableCall aes (.inl q)
        modify fun s => { s with log := s.log ++ [(q, y)] }
        pure y
      else forward (.inl (.inr (.inl q)))
  | .inr (.inr x) => tableCall aes (.inr x)

/-- A call of an emulated honest operator. A stream under a key that the coalition lacks is uniform
(CDI05, and GS20, Lemma 4, Hybrid 2). -/
def honestCall : QueryImpl (LocalSpec C) (TableM C) := fun t =>
  match t with
  | .inl n => forward (.inl (.inl n))
  | .inr (.inl q) => if isSetupQuery q then tableCall aes (.inl q) else forward (.inl (.inr (.inl q)))
  | .inr (.inr x) =>
      if Hidden D x.1 then StateT.mk fun s => do
        let (y, streams) ← liftComp (((PrgInput C →ₒ Bit).randomOracle x).run s.streams) (LocalSpec C + TsigSpec C)
        pure (y, { s with streams := streams })
      else tableCall aes (.inr x)

/-- The adversary and the emulated honest operators in the world of the forger. -/
def reductionRoles : Roles C (TableM C) :=
  ⟨fun oa => simulateQ (adversaryCall aes) oa, fun oa => simulateQ (honestCall aes D) oa⟩

/-- A write of `value` into cell `q` of the own table, if the cell is empty. -/
def writeTable (q : Query C) (value : HashOutput) : TableM C Unit :=
  modify fun s => if (s.table q).isSome then s else { s with table := s.table.cacheQuery q value }

/-! ## The seed generation -/

/-- The reveal of corrupt operator `j` to `i`, from the call of `H` that opens its commitment
(CDG+18, Theorem 6). -/
def extractReveal (phase : Phase) (calls : CallLog C) (sent : C.Party → C.Party → Option (Msg E)) (j i : C.Party) :
    List HashOutput :=
  (calls.findSome? fun (q, out) => match q with
    | .commit phase' j' i' reveal =>
      if phase' = phase ∧ j' = j ∧ i' = i ∧ [out] = Msg.hashesOf (sent j i) then some reveal else none
    | _ => none).getD []

/-- The seed generation with emulated honest operators. After the commit round, it extracts the
reveals of the coalition and writes the derived keys of the public key and of `corrupt`. -/
def seedGenEmulation (parameter : PublicParameter) (corrupt : C.Party → Option (Keys C))
    (net : Adversary C E Unit PEmpty PEmpty) : TableM C (net.State × (C.Party → Option (Keys C))) := do
  let Ro := reductionRoles aes D
  let state ← Ro.adversary (net.start (corruptInputs D fun _ => ()) [])
  let parts ← Ro.honest (liftComp (OverPermutation.sequenceFin fun (_ : C.Party) => (sampleParts : ProbComp (Parts C))) _)
  let steps ← startSteps Ro D fun i => (seedGenWith i (parts i) : PartyM C E RealSpec (Keys C))
  let (state, steps, sent) ← stepRound Ro D net noFunctionality state steps
  let log := (← get).log
  let firstHonest := fun (S : Finset C.Party) => (C.parties.find? fun i => i ∈ S ∧ i ∉ D.1).getD (firstParty C)
  let view := fun (i j : C.Party) =>
    if j ∈ D.1 then readReveal .seedGen (extractReveal .seedGen log sent j i) i j else parts j
  let high ← Ro.honest (liftComp ($ᵗ HashOutput) _)
  writeTable (.derive .seedGen .parameter (C.parties.map fun j => (view (firstHonest Finset.univ) j).parameter))
    (high >>> digestBits <<< digestBits ||| parameter.setWidth 256)
  for T in C.terms do
    match C.parties.find? fun j => j ∈ D.1 ∧ j ∈ C.holders T with
    | some j =>
        writeTable (.derive .seedGen .term ((C.parties.filter (· ∈ C.holders T)).map fun k =>
          (view (firstHonest (C.holders T)) k).term T)) (((corrupt j).map (·.seed T)).getD 0)
    | none => pure ()
  for j in C.parties do
    for i in C.parties do
      if h : j ∈ D.1 ∧ i ∉ D.1 then
        let p := C.pairOf i j (fun e => h.2 (e ▸ h.1))
        writeTable (.derive .seedGen .pair [(view i p.1.1).pair p.1.2, (view i p.1.2).pair p.1.1])
          (((corrupt j).map (·.pairKey i)).getD 0)
  executeRounds Ro D net noFunctionality (setupRounds - 1) state steps

/-! ## The runs of the trees -/

/-- `newTree` with the building blocks `buildingBlocks`. -/
def newTreeWith {ι : Type} {G : OracleSpec ι}
    (buildingBlocks : Context C → ℕ → List Job → RunBuildingBlocks C E G) (i : C.Party) (keys : Keys C)
    (top : TopTree) (tree : Tree) : PartyM C E G TreeOutput := do
  let some output ← (ceremonyOutput (m := StateT (ℕ × ℕ) (PartyM C E G))
      (fun oa => StateT.lift (oracleStep (tweakable oa))) keys.parameter
      (ceremonyRun K circuits settings buildingBlocks i keys) top tree).run' (0, 0) | failure
  pure output

/-- `ceremonyOutput` of bottom tree `b` with `randomizer` in the place of the randomizer search. -/
def bottomOutputWith {m : Type → Type} [Monad m] (lift : ∀ {α : Type}, OracleComp HashSpec α → m α)
    (parameter : PublicParameter) (run : List Job → m (Option (List (List Bit)))) (top : TopTree)
    (b : Fin (2 ^ layerHeight)) (randomizer : Randomizer) : m (Option TreeOutput) := do
  let keys := (List.finRange (2 ^ layerHeight)).flatMap fun k =>
    (List.finRange chainCount).map fun l => (bottomKey b k, l)
  let some outputs ← run (bottomJobs b) | pure none
  let cpk := fun (e : KeyIndex) (l : ChainIndex) =>
    let bits := outputs.getD (keys.idxOf (e, l)) []
    (digestAt bits 0, digestAt bits 1, digestAt bits 2)
  let commitment := fun (e : KeyIndex) => digestAt (outputs.getD (keys.length + e.val % 2 ^ layerHeight) []) 0
  let root ← lift (merkleNode parameter bottomLayer (fun e l => (cpk e l).2.2) layerHeight b.val)
  let message := littleEndianBytes 16 root
  let digest ← lift (Verification.messageDigestWithHash parameter topLayer (topKey b) message randomizer)
  let some encoding := Codeword.decode digest | pure none
  let some values ← run (signJobs b encoding) | pure none
  let path ← lift (merklePath parameter topLayer top.chainEnd (topKey b))
  let signature : LayerSignature := ⟨randomizer, fun l => digestAt (values.getD l.val []) 0, path⟩
  let topRoot ← lift (Verification.layerRootWithHash parameter topLayer (topKey b) message signature)
  if topRoot ≠ some top.root then pure none else
  pure (some (.bottom ⟨cpk, commitment, root, signature⟩))

/-- `newTreeWith` for bottom tree `b` with `bottomOutputWith`. -/
def newBottomWith {ι : Type} {G : OracleSpec ι}
    (buildingBlocks : Context C → ℕ → List Job → RunBuildingBlocks C E G) (i : C.Party) (keys : Keys C)
    (top : TopTree) (b : Fin (2 ^ layerHeight)) (randomizer : Randomizer) : PartyM C E G TreeOutput := do
  let some output ← (bottomOutputWith (m := StateT (ℕ × ℕ) (PartyM C E G))
      (fun oa => StateT.lift (oracleStep (tweakable oa))) keys.parameter
      (ceremonyRun K circuits settings buildingBlocks i keys) top b randomizer).run' (0, 0) | failure
  pure output

/-- The openings of each batch of a run of the top tree, from the top tree of the dealer. -/
def topLeak (top : TopTree) : List (List (List Bit)) :=
  chunks settings.batchSize (topJobs.map fun job => match job.kind with
    | .chainEnd e l => bitsOfDigest (top.chainEnd e l)
    | _ => [])

/-- The openings of each batch of a run of bottom tree `b`, from the answer `(tree, ρ)` of `tree b`. -/
def bottomLeak (b : Fin (2 ^ layerHeight)) (tree : BottomTree) (ρ : Digest) : List (List (List Bit)) :=
  chunks settings.batchSize ((bottomJobs b).map fun job => match job.kind with
    | .chainRow e l => bitsOfDigest (tree.cpk e l).1 ++ bitsOfDigest (tree.cpk e l).2.1 ++ bitsOfDigest (tree.cpk e l).2.2
    | .commitment e => bitsOfDigest (tree.commitment e)
    | .randomizer => bitsOfDigest ρ
    | _ => []) ++
  chunks settings.batchSize ((List.finRange chainCount).map fun l => bitsOfDigest (tree.topSignature.chainValues l))

/-- The building blocks of an emulated run, after the simulator of GS20, Theorem 2. The opening of
batch `k` shifts the first lacked term by `openings` and the clear outputs (MPClan, Appendix B). -/
def shiftedBuildingBlocks (parameter : PublicParameter) (seeds : C.Term → HashOutput)
    (openings : List (List (List Bit))) (ctx : Context C) (k : ℕ) (batch : List Job) :
    RunBuildingBlocks C E RealSpec :=
  { realRunBuildingBlocks K ctx settings.mode with
    output := fun v count => do
      let clear ← StateT.lift (oracleStep (batch.mapM (evalJob circuits parameter seeds)))
      let shift := fun g => ((openings.getD k []).flatten.getD g 0) + (clear.flatten.getD g 0)
      StateT.lift (openRep K ctx (fun T g => if lackedTerm D.1 = some T then v T g + shift g else v T g) count) }

/-- `treeProgram` with `buildingBlocks`, and for a bottom tree with the randomizer of the dealer in
the place of the search. -/
def emulatedProgram (buildingBlocks : Context C → ℕ → List Job → RunBuildingBlocks C E RealSpec)
    (randomizer : Randomizer) (i : C.Party) (operator : OperatorState C) : Tree → PartyM C E RealSpec TreeOutput
  | .top => match operator.keys with
    | some keys => newTreeWith K circuits settings buildingBlocks i keys emptyTop .top
    | none => failure
  | .bottom b => match operator.keys, operator.top with
    | some keys, some top => newBottomWith K circuits settings buildingBlocks i keys top b randomizer
    | _, _ => failure

/-- The monad of the forger after the seed generation, with the emulated operators in the state. -/
abbrev RedM (C : Committee) (σ : Type) := StateT (RealState C σ) (TableM C)

/-- One emulated run of `tree`, as `treeRun`, with the openings and the randomizer of the dealer. -/
def emulatedRun (net : Adversary C E Unit PEmpty PEmpty) (openings : List (List (List Bit)))
    (randomizer : Randomizer) (tree : Tree) : RedM C net.State Unit := do
  let s ← get
  let keys := fun i => (s.operators i).keys
  let buildingBlocks := shiftedBuildingBlocks K circuits settings D (gameParameter D keys) (gameSeeds D keys) openings
  let (state, outputs) ← StateT.lift (executePhase (reductionRoles aes D) D net noFunctionality
    (treeFuel circuits settings) s.adversary fun i =>
      emulatedProgram K circuits settings buildingBlocks randomizer i (s.operators i) tree)
  let (state, ok) ← StateT.lift (voteRound (reductionRoles aes D) D net state fun i =>
    (outputs i).map (treeVote tree))
  let operators := fun i => (s.operators i).keep (committed ok outputs i) tree
  let runs := Function.update s.runs tree (s.runs tree + 1)
  set (⟨state, operators, runs, s.closed, s.flag⟩ : RealState C net.State)

/-- At most `count` emulated runs of `tree`, as `treeRuns`. -/
def emulatedRuns (net : Adversary C E Unit PEmpty PEmpty) (openings : List (List (List Bit)))
    (randomizer : Randomizer) (tree : Tree) : ℕ → RedM C net.State Unit
  | 0 => pure ()
  | count + 1 => do
    if mayRun runLimit D (← get) tree then
      emulatedRun K circuits settings aes D net openings randomizer tree
      emulatedRuns net openings randomizer tree count

/-! ## The signing oracles of the forger -/

/-- A request of bottom tree `b`, as `treeRequest`. The forger asks `tree b`, and it runs the tree
with the answer, or nothing when the answer is `none`. -/
def emulatedTreeRequest (net : Adversary C E Unit PEmpty PEmpty) (b : Fin (2 ^ layerHeight)) :
    RedM C net.State (Option (BottomTree × Digest)) := do
  let dealt : Option (BottomTree × Digest) ← StateT.lift (tsigCall (.tree b))
  match dealt with
  | some (tree, ρ) =>
      emulatedRuns K circuits settings runLimit aes D net (bottomLeak settings b tree ρ) tree.topSignature.randomizer
        (.bottom b) 1
  | none => pure ()
  let s ← get
  match heldBottom D s.operators b, dealt with
  | some tree, some (_, ρ) => pure (some (tree, ρ))
  | _, _ => pure none

/-- A signing request to emulated operator `i`, as `signRequest`. An operator that holds the trees
of `e` forwards it to `tsigGame`. -/
def emulatedSignRequest {σ : Type} (i : C.Party) (e : KeyIndex) (q : TsigQuery C) : RedM C σ (TsigSpec C q) := do
  modify fun s : RealState C σ => { s with closed := Function.update s.closed (treeOf e) true }
  let s ← get
  match (s.operators i).keys, (s.operators i).top, (s.operators i).bottom (treeOf e) with
  | some _, some _, some _ => StateT.lift (tsigCall q)
  | _, _, _ => pure (noAnswer q)

/-- The oracles of `forge`, as `realOracles` and the state cell of `dkgSigning`. -/
def forgeOracles (net : Adversary C E Unit PEmpty PEmpty) :
    QueryImpl (LocalSpec C + (TsigSpec C + StateSpec net.State)) (RedM C net.State) := fun t =>
  match t with
  | .inl t => StateT.lift (adversaryCall aes t)
  | .inr (.inl (.corrupt i)) => pure (noAnswer (.corrupt i))
  | .inr (.inl (.tree b)) => emulatedTreeRequest K circuits settings runLimit aes D net b
  | .inr (.inl (.round1 i J e message)) => emulatedSignRequest i e (.round1 i J e message)
  | .inr (.inl (.round2 i J e message parts)) => emulatedSignRequest i e (.round2 i J e message parts)
  | .inr (.inr .read) => (·.adversary) <$> (get : RedM C net.State _)
  | .inr (.inr (.write state)) => modify fun s : RealState C net.State => { s with adversary := state }

/-- A forgery with zero entries. -/
def idleForgery : Forgery := ⟨0, ⟨⟨0, by simp [lifetime]⟩, fun _ => ⟨0, fun _ => 0, fun _ => 0⟩⟩⟩

/-! ## The forger -/

/-- The forger of `tsigGame` from an adversary `A` of `dkgTsigGame` with the static coalition `D`
(Gurkan and others, the proofs of Lemmas 3 to 5). It runs `dkgTsigRun` with emulated operators,
and then `forge` on the key of `tsigGame`, or `idleForgery` with no honest top tree. -/
def dkgReduction (A : DkgTsigAdversary C E) : TsigAdversary C := fun pk top =>
  (do
    let corrupt ← OverPermutation.sequenceFin fun i =>
      if i ∈ D.1 then tsigCall (.corrupt i) else (pure none : TableM C (Option (Keys C)))
    let (state, keys) ← seedGenEmulation aes D pk.parameter corrupt A.net
    let (state, ok) ← voteRound (reductionRoles aes D) D A.net state fun i =>
      (keys i).map fun _ => (.vote 0 0 [bitsOfDigest pk.parameter] : Query C)
    let start : RealState C A.net.State :=
      ⟨state, fun i => ⟨committed ok keys i, none, fun _ => none⟩, fun _ => 0, fun _ => false, false⟩
    (do
      emulatedRuns K circuits settings runLimit aes D A.net (topLeak settings top) 0 .top runLimit
      match topHolder D (← get).operators with
      | none => pure idleForgery
      | some _ => simulateQ (forgeOracles K circuits settings runLimit aes D A.net) (A.forge pk top)).run' start).run'
    ⟨∅, ∅, []⟩

end ThresholdLeanXmss
