import Lean

open Lean

namespace PrecisionTransport

def rename (changes : NameMap Name) (n : Name) : Name :=
  (changes.find? n).getD n

partial def translate (changes : NameMap Name) (e : Expr) : Expr :=
  e.replace fun
  | .const n ls => some (.const (rename changes n) ls)
  | .proj n k x => some (.proj (rename changes n) k (translate changes x))
  | _ => none

def transfer (changes : NameMap Name) (n : Name) : CoreM Unit := do
  let r := rename changes
  let t := translate changes
  let env ← getEnv
  let some ci := env.find? n | throwError "Unknown declaration {n}"
  match ci with
  | .defnInfo d =>
    addDecl (.defnDecl {d with name := r n, type := t d.type, value := t d.value, all := d.all.map r})
  | .thmInfo d =>
    addDecl (.thmDecl {d with name := r n, type := t d.type, value := t d.value, all := d.all.map r})
  | .inductInfo d =>
    unless d.all == [n] do throwError "Mutual induction at {n}"
    let ctors ← d.ctors.mapM fun c => do
      let some (.ctorInfo m) := env.find? c | throwError "Missing constructor {c}"
      pure ({name := r c, type := t m.type} : Constructor)
    addDecl (.inductDecl d.levelParams d.numParams [{name := r n, type := t d.type, ctors}] false)
  | _ => throwError "Expected a definition, theorem or inductive type at {n}"

def liftBlock (base : List (Name × Name)) (names : List Name) : CoreM Unit := do
  let env ← getEnv
  let mut changes := base.foldl (fun a (n,m) => a.insert n m) ({} : NameMap Name)
  for n in names do
    changes := changes.insert n (`Numeric ++ n)
    if let some (.inductInfo d) := env.find? n then
      for c in d.ctors do
        changes := changes.insert c (`Numeric ++ c)
  for n in names do
    transfer changes n

end PrecisionTransport
