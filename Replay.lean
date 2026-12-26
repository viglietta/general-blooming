import Lean.Replay
import Lean.Util.Path

open Lean

private def readParts (m : Name) : IO (ModuleData × ModuleData) := do
  let main ← findOLean m
  let mut files := #[main]
  for l in [OLeanLevel.server, OLeanLevel.private] do
    let f := l.adjustFileName main
    if ← f.pathExists then files := files.push f
  let parts ← readModuleDataParts files
  let some (first, _) := parts[0]? | throw <| IO.userError s!"No data in {m}"
  let some (last, _) := parts.back? | throw <| IO.userError s!"No constants in {m}"
  return (first, last)

private def replay (names : Array String) (start stop : Nat) : IO Nat := do
  initSearchPath (← findSysroot)
  unless start < stop && stop ≤ names.size do throw <| IO.userError "Empty or invalid range"
  let mut localNames : NameSet := {}
  for name in names.extract start names.size do
    localNames := localNames.insert name.trimAscii.toString.toName
  let localModule := fun m => localNames.contains m
  let mut imports := #[]
  let mut data := #[]
  let mut seen : NameSet := {}
  for name in names.extract start stop do
    let m := name.trimAscii.toString.toName
    unless localModule m && !seen.contains m do
      throw <| IO.userError s!"Unexpected or duplicate module {m}"
    let (header, md) ← readParts m
    for i in header.imports do
      if localModule i.module then
        unless seen.contains i.module do
          throw <| IO.userError s!"{m} precedes its import {i.module}"
      else if !imports.contains i then
        imports := imports.push i
    seen := seen.insert m
    data := data.push (m, md)
  let base ← importModules imports {} 0
  for m in base.header.moduleNames do
    if localModule m then throw <| IO.userError s!"Project module in base: {m}"
  let mut kernel := base.toKernelEnv
  let mut checked := 0
  for (_, md) in data do
    let mut decls : Std.HashMap Name ConstantInfo := {}
    for ci in md.constants do decls := decls.insert ci.name ci
    kernel ← kernel.replay decls
    for ci in md.constants do
      if let .thmInfo orig := ci then
        let some (.thmInfo thm) := kernel.find? ci.name
          | throw <| IO.userError s!"Missing theorem {ci.name}"
        unless thm.type == orig.type do throw <| IO.userError s!"Changed theorem {ci.name}"
        checked := checked + 1
  return checked

private def modules : IO (Array String) := do
  return (← IO.FS.lines "ReplayOrder.txt")

private partial def batch (path : String) (a b : Nat) : IO Nat := do
  let result ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := #["-j1", "-M4096", "--run", "Replay.lean", path, toString a, toString b] }
  if result.exitCode != 0 then
    let msg := result.stdout ++ result.stderr
    if b > a+1 && msg.toLower.contains "out of memory" then
      let mid := (a+b)/2
      let first ← batch path a mid
      return first + (← batch path mid b)
    throw <| IO.userError s!"Replay failed for modules {a+1}–{b}\n{msg}"
  let some n := result.stdout.trimAscii.toString.toNat?
    | throw <| IO.userError s!"Unexpected replay result\n{result.stdout}"
  return n

private def checkAll : IO Unit := do
  let names ← modules
  let cut := names.idxOf "DiskComplexity"
  IO.FS.withTempFile fun h path => do
    h.putStrLn (String.intercalate "\n" names.toList)
    h.flush
    let mut a := 0
    let mut total := 0
    while a < names.size do
      let limit := if a < cut then cut else if a == cut then cut+1 else names.size
      let b := min (a+200) limit
      IO.println s!"Replaying modules {a+1}–{b} of {names.size}"
      (← IO.getStdout).flush
      total := total + (← batch path.toString a b)
      a := b
    IO.println s!"Kernel replay checked {total} theorem declarations in {names.size} modules."

def main (args : List String) : IO Unit := do
  match args with
  | [] => checkAll
  | [path, a, b] =>
    let some start := a.toNat? | throw <| IO.userError "Invalid start"
    let some stop := b.toNat? | throw <| IO.userError "Invalid stop"
    IO.println (← replay (← IO.FS.lines path) start stop)
  | _ => throw <| IO.userError "Run lake env lean --run Replay.lean"
