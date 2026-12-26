import Results

set_option maxHeartbeats 200000000 in
open Lean in
run_cmd do
  let env ← getEnv
  let lines := (include_str "ReplayOrder.txt").splitOn "\n"
  let mut pending : NameSet := {}
  for s in lines do
    let m := s.trimAscii.toString.toName
    if s.trimAscii.isEmpty then continue
    if pending.contains m then throwError "Duplicate module {m}"
    pending := pending.insert m
  unless pending.contains `Results do throwError "Missing Results"
  let mut queue : List Name := []
  let mut count : Nat := 0
  let mut total : Nat := 0
  for m in env.header.moduleNames, md in env.header.moduleData do
    unless pending.contains m do continue
    pending := pending.erase m
    total := total + 1
    for n in md.constNames do
      if let some (.thmInfo _) := env.find? n then
        count := count + 1
        queue := n :: queue
  unless pending.isEmpty do throwError "Missing modules {pending.toList}"
  let mut seen : NameSet := {}
  let mut axioms : NameSet := {}
  while !queue.isEmpty do
    let n := queue.head!
    queue := queue.tail
    if seen.contains n then continue
    seen := seen.insert n
    if let some decl := env.find? n then
      if let .axiomInfo _ := decl then
        unless [`propext, `Classical.choice, `Quot.sound].contains n do
          throwError "Unapproved axiom {n}"
        axioms := axioms.insert n
      for d in decl.getUsedConstantsAsSet do
        if !seen.contains d then queue := d :: queue
    else throwError "Missing declaration {n}"
  logInfo m!"Checked {count} theorem declarations in {total} modules. Axioms {axioms.toList}"

#print axioms GeneralBlooming.theorem_one
#print axioms GeneralBlooming.theorem_two
#print axioms GeneralBlooming.geometric_input_test
#print axioms GeneralBlooming.geometric_languages
#print axioms SurfaceExact.Polygon.Cells.euler_iff
#print axioms Welded.Valid.relative_decomposition
#print axioms Welded.forced_interior_collision
#print axioms GeneralBlooming.pspace_complete
#print axioms GeneralBlooming.polygon_input_verification
#print axioms GeneralBlooming.polygon_reduction
#print axioms GeneralBlooming.restrictions
#print axioms GeneralBlooming.input_verification
#print axioms GeneralBlooming.common_reduction
#print axioms GeneralBlooming.no_blooming
