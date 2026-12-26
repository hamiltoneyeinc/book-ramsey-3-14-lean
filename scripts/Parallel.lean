/- Adapted from leaps-in-bounds scripts/check_lean.lean (d2293e74, MIT).
   Check all private declarations without executing proof module initializers.
   lean -j 8 --run Parallel.lean [--jobs N] <input.json> -/
import Lean

open Lean

/-- Axioms a proof may depend on. Notably excludes `sorryAx` and
`Lean.ofReduceBool` (used by `native_decide`, which trusts the compiler). -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

structure Cert where
  id : String
  statementModule : Name
  statement : Name
  args : List Expr
  proofModule : Name
  thm : Name

/-- A statement argument: a natural number, or a list of `[c, m]` pairs with
`c` an integer and `m` a natural number, as a `List (ℤ × ℕ)`. -/
def argOfJson (j : Json) : Except String Expr := do
  match j with
  | .arr pairs =>
    let pairs ← pairs.toList.mapM fun p => do
      let #[c, m] := (← p.getArr?) | throw s!"expected a pair [c, m], not {p}"
      return ((← fromJson? c : Int), (← fromJson? m : Nat))
    return toExpr pairs
  | _ => return mkNatLit (← fromJson? j)

def Cert.ofJson (j : Json) : Except String Cert := do
  let name (field : String) : Except String Name := return (← j.getObjValAs? String field).toName
  return {
    id := ← j.getObjValAs? String "id"
    statementModule := ← name "statementModule"
    statement := ← name "statement"
    args := ← (← j.getObjValAs? (List Json) "args").mapM argOfJson
    proofModule := ← name "proofModule"
    thm := ← name "theorem"
  }

/-- Check one certificate, returning an error message if it fails. -/
def check (env : Environment) (c : Cert) : IO (Option String) := do
  -- The statement must be the trusted one, not a declaration of the same name
  -- elsewhere. (Importing two declarations with the same name fails.)
  unless (env.getModuleIdxFor? c.statement).isSome &&
      env.getModuleIdxFor? c.statement == env.getModuleIdx? c.statementModule do
    return s!"{c.statement} is not declared in {c.statementModule}"
  let some info := env.find? c.thm
    | return s!"Unknown theorem {c.thm}"
  unless env.getModuleIdxFor? c.thm == env.getModuleIdx? c.proofModule do
    return s!"{c.thm} is not declared in {c.proofModule}"
  let .thmInfo val := info
    | return s!"{c.thm} is not a theorem"
  unless val.levelParams.isEmpty do
    return s!"{c.thm} has universe parameters"
  let expected := mkAppN (mkConst c.statement) c.args.toArray
  unless val.type == expected || Kernel.isDefEqGuarded env {} val.type expected do
    return s!"{c.thm} has type `{val.type}`, not `{expected}`"
  return none

/-- The constants that the declaration `c` refers to directly. -/
def directDeps (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.axiomInfo v) => v.type.getUsedConstants
  | some (.defnInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.thmInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.opaqueInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.ctorInfo v) => v.type.getUsedConstants
  | some (.recInfo v) => v.type.getUsedConstants
  | some (.inductInfo v) => v.type.getUsedConstants ++ v.ctors.toArray
  | some (.quotInfo _) | none => #[]

/-- The disallowed axioms that each of `thms` depends on, for those that
depend on any. Walks the declarations directly rather than using
`collectAxioms`, which reads axiom lists stored in compiled modules, and those
come from the submission. All the theorems share one walk, which records who
uses each constant, so the theorems that reach a disallowed axiom can be found
by walking back from it. -/
def disallowedAxioms (env : Environment) (thms : List Name) : NameMap (List Name) := Id.run do
  let mut seen : NameSet := thms.foldl (·.insert ·) {}
  let mut stack := thms
  let mut users : NameMap (Array Name) := {}
  let mut disallowed : List Name := []
  while true do
    let c :: rest := stack | break
    stack := rest
    if let some (.axiomInfo _) := env.find? c then
      unless c ∈ allowedAxioms do disallowed := c :: disallowed
    for d in directDeps env c do
      users := users.insert d ((users.getD d #[]).push c)
      unless seen.contains d do
        seen := seen.insert d
        stack := d :: stack
  let thmSet : NameSet := thms.foldl (·.insert ·) {}
  let mut result : NameMap (List Name) := {}
  for ax in disallowed do
    let mut reached : NameSet := NameSet.empty.insert ax
    let mut queue := [ax]
    while true do
      let c :: rest := queue | break
      queue := rest
      if thmSet.contains c then
        result := result.insert c (ax :: result.getD c [])
      for u in users.getD c #[] do
        unless reached.contains u do
          reached := reached.insert u
          queue := u :: queue
  return result

/-- Modules whose compiled files come from the submission rather than from the
trusted build. -/
def isProofModule (module : Name) : Bool :=
  (`LeapsInBounds.Proofs).isPrefixOf module

abbrev Decls := Std.HashMap Name ConstantInfo
abbrev Row := Name × Decls

def isFoundation (m : Name) : Bool :=
  m == `LeapsInBounds.Proofs.B314.CoreEval || m == `LeapsInBounds.Proofs.B314.FastB.Core

def independent (data : ModuleData) : Bool :=
  data.imports.all fun i => isFoundation i.module || (`Init).isPrefixOf i.module

structure Plan where
  trusted : Array Import
  foundationModules : Array Import
  foundation : Decls
  leaves : Array Row
  conclusions : Decls
  skipped : Decls
  owners : Std.HashMap Name Name

def layout (env : Environment) : IO Unit := do
  unless env.header.moduleNames.size == env.header.moduleData.size do
    throw <| .userError "Mismatched module arrays"
  for m in env.header.moduleNames, data in env.header.moduleData do
    unless data.constNames.size == data.constants.size do
      throw <| .userError s!"Mismatched constant arrays in {m}"
    for n in data.constNames, v in data.constants do
      unless n == v.name do throw <| .userError s!"Invalid constant name {n} in {m}"

/-- Check every edge of the trusted subgraph, including transitive dependencies.
    A proof cannot enter this base without a first trusted-to-proof edge. -/
def verifyTrusted (env : Environment) (p : Plan) : IO Unit := do
  let mut count := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    if isProofModule m then continue
    count := count + 1
    for i in data.imports do
      if isProofModule i.module then throw <| .userError s!"Proof in trusted base via {m}"
    for n in data.constNames do
      if p.owners.contains n then throw <| .userError s!"Proof/trusted collision {n} in {m}"
  unless count == p.trusted.size && p.trusted.all (fun i =>
      !isProofModule i.module && (env.getModuleIdx? i.module).isSome) do
    throw <| .userError "Changed trusted module set"

-- Only safe declarations from the helper's own module are in ds.
def runtimeHelper (ds : Decls) (v : ConstantInfo) : Bool :=
  let safeDef (n : Name) := ds[n]? matches some (.defnInfo { safety := .safe, .. })
  match v, v.name with
  | .defnInfo d, .str base "_unsafe_rec" => d.safety == .partial && safeDef base
  | .defnInfo d, .str (.str ind "ctorIdx") "_impl" =>
    d.safety == .unsafe && safeDef (.str ind "ctorIdx") && (ds[ind]? matches some (.inductInfo _))
  | _, _ => false

def inspectProofs (env : Environment) : IO Plan := do
  layout env
  let mut trusted := #[]
  let mut foundationModules := #[]
  let mut foundation : Decls := {}
  let mut leaves := #[]
  let mut conclusions : Decls := {}
  let mut skipped : Decls := {}
  let mut owners : Std.HashMap Name Name := {}
  let mut dupThms : Std.HashMap Name Name := {}
  let mut duplicates := #[]
  let mut unsafeNames := #[]
  let mut partialNames := #[]
  let mut fastP := 0
  let mut fastB := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    if !isProofModule m then
      trusted := trusted.push { module := m : Import }
      continue
    let leaf := independent data
    let mut ds : Decls := {}
    let mut helpers := #[]
    for n in data.constNames, v in data.constants do
      if let some prev := owners[n]? then
        -- Only a theorem already in the conclusion map can have a second owner.
        unless !isFoundation m && !leaf && prev != m && !dupThms.contains n &&
            (v matches .thmInfo _) && conclusions[n]? == some v do
          throw <| .userError s!"Invalid duplicate {n} in {prev}, {m}"
        dupThms := dupThms.insert n m
        duplicates := duplicates.push s!"{n} in {prev}, {m}"
        continue
      owners := owners.insert n m
      if v.isUnsafe || v.isPartial then helpers := helpers.push v
      else ds := ds.insert n v
    for v in helpers do
      unless runtimeHelper ds v do
        throw <| .userError s!"Invalid unsafe or partial declaration {v.name} in {m}"
      skipped := skipped.insert v.name v
      if v.isUnsafe then unsafeNames := unsafeNames.push s!"{m}: {v.name}"
      else partialNames := partialNames.push s!"{m}: {v.name}"
    if isFoundation m then
      unless leaf do throw <| .userError s!"Invalid foundation imports in {m}"
      foundationModules := foundationModules.push { module := m : Import }
      for (n,v) in ds do foundation := foundation.insert n v
    else if leaf then
      leaves := leaves.push (m, ds)
      if (`LeapsInBounds.Proofs.B314.FastP).isPrefixOf m then fastP := fastP + 1
      if (`LeapsInBounds.Proofs.B314.FastB).isPrefixOf m then fastB := fastB + 1
    else
      for (n,v) in ds do conclusions := conclusions.insert n v
  let p := {trusted, foundationModules, foundation, leaves, conclusions, skipped, owners : Plan}
  verifyTrusted env p
  -- The complete skip set must be known before inspecting even the first dependency.
  for m in env.header.moduleNames, data in env.header.moduleData do
    if !isProofModule m then continue
    for n in data.constNames, v in data.constants do
      let idx := env.getModuleIdxFor? n
      unless env.find? n == some v && idx.isSome && (idx == env.getModuleIdx? owners[n]! ||
          idx == dupThms[n]?.bind env.getModuleIdx?) do
        throw <| .userError s!"Ambiguous original declaration {n} in {m}"
      if !skipped.isEmpty && !skipped.contains n then
        for dep in v.getUsedConstantsAsSet do
          if skipped.contains dep then
            throw <| .userError s!"Kernel reference to skipped {dep} from {n} in {m}"
  IO.eprintln (Json.mkObj [
    ("proof_modules", toJson (env.header.moduleNames.size - trusted.size)),
    ("proof_entries", toJson (owners.size + dupThms.size)),
    ("proof_names", toJson owners.size), ("trusted_modules", toJson trusted.size),
    ("replay_names", toJson (owners.size - skipped.size)), ("skipped", toJson skipped.size),
    ("skipped_references", toJson 0),
    ("foundation_modules", toJson foundationModules.size), ("foundation", toJson foundation.size),
    ("leaves", toJson leaves.size), ("fastP", toJson fastP), ("fastB", toJson fastB),
    ("conclusions", toJson conclusions.size), ("duplicates", toJson duplicates),
    ("unsafe", toJson unsafeNames), ("partial", toJson partialNames)]).compress
  return p

def verifyKernel (base kEnv : Kernel.Environment) (ds skipped : Decls) : IO Unit := do
  for (n, _) in skipped do
    unless (kEnv.find? n).isNone do throw <| .userError s!"Skipped declaration in kernel: {n}"
  -- Includes the constructors and recursors generated by inductive replay.
  for (n, v) in ds do
    unless (base.find? n).isNone && kEnv.find? n == some v do
      throw <| .userError s!"Missing, changed or previously present kernel declaration {n}"
  let size (k : Kernel.Environment) := k.constants.foldStage2 (fun n _ _ => n + 1) 0
  unless size kEnv == size base + ds.size do
    throw <| .userError "Unexpected generated kernel declarations"

def replayLeaves (leafBase : Kernel.Environment) (rows : Array Row) (skipped : Decls) (jobs : Nat) :
    IO (Array Row) := do
  let live ← IO.mkRef ([] : List (Task (Except IO.Error Row)))
  let mut pending := []
  let mut completed := #[]
  let mut next := 0
  try
    while next < rows.size || !pending.isEmpty do
      while next < rows.size && pending.length < jobs do
        let (m, ds) := rows[next]!
        let task ← IO.asTask do
          let t ← IO.monoMsNow
          try
            let kEnv ← leafBase.replay ds
            verifyKernel leafBase kEnv ds skipped
          catch e => throw <| IO.userError s!"Leaf {m}: {e}"
          if rows.size ≤ 64 then IO.eprintln s!"leaf {m} {(← IO.monoMsNow) - t}ms"
          return (m, ds)
        pending := task :: pending
        live.set pending
        next := next + 1
      let task :: rest := pending | throw <| .userError "Empty worker pool"
      let (res, remaining) ← IO.waitAny' (task :: rest)
      pending := remaining
      live.set pending
      completed := completed.push (← IO.ofExcept res)
      if completed.size % 25 == 0 || completed.size == rows.size then
        IO.eprintln s!"Replayed {completed.size}/{rows.size} independent modules"
  finally
    for task in ← live.get do discard <| IO.wait task
  return completed

def assemble (p : Plan) (completed : Array Row) : IO Kernel.Environment := do
  let mut checked := p.foundation
  let mut done : Std.HashSet Name := {}
  for (m, ds) in completed do
    if done.contains m then throw <| .userError s!"Stage 3: repeated result {m}"
    done := done.insert m
    for (n,v) in ds do
      unless p.owners[n]? == some m do throw <| .userError s!"Stage 3: wrong owner {n}"
      checked := checked.insert n v
  unless done.size == p.leaves.size && p.leaves.all (done.contains ·.1) do
    throw <| .userError "Stage 3: incomplete leaf task coverage"
  -- Earlier helpers occur only as exact re-import expectations, never as replay inputs.
  let mut remaining := p.skipped
  for (n, v) in p.skipped do
    let m := p.owners[n]!
    if isFoundation m || done.contains m then
      checked := checked.insert n v
      remaining := remaining.erase n
  let checkedModules := p.foundationModules ++ p.leaves.map fun r => { module := r.1 : Import }
  let ready ← importModules (p.trusted ++ checkedModules) {}
  layout ready
  verifyTrusted ready p
  let mut seen : Std.HashSet Name := {}
  for m in ready.header.moduleNames, data in ready.header.moduleData do
    if !isProofModule m then continue
    unless isFoundation m || done.contains m do throw <| .userError s!"Unexpected module {m}"
    for n in data.constNames, v in data.constants do
      unless !seen.contains n && p.owners[n]? == some m && checked[n]? == some v &&
          ready.find? n == some v && ready.getModuleIdxFor? n == ready.getModuleIdx? m do
        throw <| .userError s!"Stage 3: unexpected or changed declaration {n} in {m}"
      seen := seen.insert n
  unless seen.size == checked.size && seen.size + p.conclusions.size + remaining.size == p.owners.size &&
      checkedModules.all (fun i => (ready.getModuleIdx? i.module).isSome) do
    throw <| .userError "Stage 3: incomplete declaration coverage"
  IO.eprintln s!"Stage 3: verified {seen.size} declarations in ready ({p.skipped.size - remaining.size} helpers)"
  let kFinal ← ready.toKernelEnv.replay p.conclusions
  verifyKernel ready.toKernelEnv kFinal p.conclusions remaining
  IO.eprintln s!"Replayed {p.conclusions.size} conclusions"
  return kFinal

def replayProofs (env : Environment) (jobs : Nat) : IO Kernel.Environment := do
  let p ← inspectProofs env
  let base ← importModules (p.trusted.filter fun i => (`Init).isPrefixOf i.module) {}
  layout base
  for m in base.header.moduleNames do
    unless (`Init).isPrefixOf m && !isProofModule m do
      throw <| .userError s!"Unexpected module in Init base {m}"
  let leafBase ← base.toKernelEnv.replay p.foundation
  verifyKernel base.toKernelEnv leafBase p.foundation p.skipped
  IO.eprintln s!"Replayed {p.foundation.size} foundation declarations"
  let t ← IO.monoMsNow
  let completed ← replayLeaves leafBase p.leaves p.skipped jobs
  IO.eprintln s!"Leaf wall {(← IO.monoMsNow) - t}ms"
  assemble p completed

def checkGroup (group : List Cert) (jobs : Nat) : IO (List (String × Json)) := do
  let modules := (group.map (·.statementModule) ++ group.map (·.proofModule)).eraseDups
  let env ← importModules (modules.map ({ module := · })).toArray {}
  let kFinal ← replayProofs env jobs
  for c in group do
    unless isProofModule c.proofModule do throw <| .userError "Target outside proof modules"
    let some (.thmInfo v) := kFinal.find? c.thm
      | throw <| .userError s!"Missing checked theorem {c.thm}"
    unless env.find? c.thm == some (.thmInfo v) do
      throw <| .userError s!"Changed theorem {c.thm}"
  let mut errors : List (String × Json) := []
  let mut passed : List Cert := []
  for c in group do
    match ← check env c with
    | some err => errors := (c.id, toJson err) :: errors
    | none => passed := c :: passed
  let disallowed := disallowedAxioms env (passed.map (·.thm))
  for c in passed do
    if let some axioms := disallowed.get? c.thm then
      errors := (c.id, toJson s!"Proof uses disallowed axioms: {axioms}") :: errors
  return errors

def main (args : List String) : IO UInt32 := do
  let (jobs, path) ← match args with
    | [path] => pure (8, path)
    | ["--jobs", n, path] => pure (n.toNat?.getD 0, path)
    | _ => throw <| IO.userError "usage: Parallel.lean [--jobs N] <input.json>"
  unless jobs > 0 && jobs ≤ 10 do throw <| .userError "Expected 1..10 jobs"
  let json ← IO.ofExcept <| Json.parse (← IO.FS.readFile path)
  let certs ← IO.ofExcept <| json.getArr? >>= (·.toList.mapM Cert.ofJson)
  if certs.isEmpty || (certs.map (·.id)).eraseDups.length != certs.length then
    throw <| .userError "Expected distinct certificate IDs and nonempty input"
  initSearchPath (← findSysroot)
  let errors ← try checkGroup certs jobs catch e =>
    IO.eprintln s!"Kernel attestation failed: {e}"
    pure <| certs.map fun c => (c.id, toJson s!"Kernel attestation failed: {e}")
  IO.println (Json.mkObj errors).compress
  return 0
