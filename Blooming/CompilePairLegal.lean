import CompilePairRows
import CompileProjection
import CompileHullMachine

namespace FiniteDrawing.Compile.Serial
open Complexity Occurrence Sweep SaddleShell
open Computes

namespace Computes
variable {X : Type} {s : X → Word} {A : X → Type} {c : ∀ x, A x → Word}
    {p q : ∀ x, Test (A x)}
theorem implies (h : Computes s (fun x => stream (c x) (p x)))
    (i : Computes s (fun x => stream (c x) (q x))) :
    Computes s (fun x => stream (c x) (imp (p x) (q x))) := h.negate.disj i
theorem iffTest (h : Computes s (fun x => stream (c x) (p x)))
    (i : Computes s (fun x => stream (c x) (q x))) :
    Computes s (fun x => stream (c x) (iffF (p x) (q x))) :=
  (h.implies i).conj (i.implies h)
theorem select {u : X → Prop} [∀ x, Decidable (u x)]
    (j : Computes s (fun x => [decide (u x)]))
    (h : Computes s (fun x => stream (c x) (p x)))
    (i : Computes s (fun x => stream (c x) (q x))) :
    Computes s (fun x => stream (c x) (if u x then p x else q x)) := by
  apply (j.choose h i).change
  intro x
  by_cases a : u x <;> simp [a]
end Computes

abbrev names (z : Duo) := number z.1
def positions (t : Option Bool) (z : Duo) : Corners (V:=Wire z.1) z.1 :=
  match t with
  | some b => pinned z.1 b
  | none => moving z.1

theorem corners (b : Bool) (t : Option Bool) :
    ReadsCorners duo names (fun z => positions t z (pick b z)) := by
  intro k
  have h := pick_term b t k
  cases t <;> simpa only [positions,pinned,pinOut,moving,axisAt_triple,link,names] using h

theorem all_corners :
    ReadsCorners every (fun y => names y.1) (fun y => pinned y.1.1 false y.2) := by
  intro k
  simpa only [pinned,pinOut,axisAt_triple,link,names] using every_term (some false) k

abbrev Marks := ∀ z : Duo, Mark (Wire z.1) 18
abbrev Here := ReadsMark (n:=18) duo names
abbrev Tests (p : ∀ z : Duo, Block (Wire z.1) 18) :=
  Computes duo (fun z => stream (affine (names z)) (p z))
variable {p q : Marks}
theorem graph (b : Bool) (t : Option Bool) (hp : Here p) (hq : Here q) :
    Tests (fun z => graphTest (pinned z.1 false (pick b z)) (positions t z (pick b z))
      (p z) (q z)) :=
  graph_machine names (pick_size b) (corners b (some false)) (corners b t) hp hq

theorem distinct (b : Bool) (hp : Here p) :
    Tests (fun z => distinctAt z.1 (pinned z.1 false) (p z) (pick b z)) := by
  let c := num (n:=fun z : Duo => z.1.length)
  have u := inside_machine (fun y : Σ z : Duo, Face z.1 => names y.1) every_size all_corners (hp.weaken c)
  have no := sBot every (fun y => affine (n:=18) (names y.1))
  have w := (every_eq b).select no.negate u.negate
  exact Computes.allFin (fun z i => if i = pick b z then trueF
    else .neg (insideTest (pinned z.1 false i) (p z))) duo_size w

theorem legal (r : ContactPolicy) (hp : Here p) (hq : Here q) :
    Tests (fun z => legalAt z.1 (pinned z.1 false) r z.2.1 z.2.2 (p z) (q z)) := by
  cases r with
  | original => exact agree_machine names hp hq
  | openFaces =>
    have no := sBot duo (fun z => affine (n:=18) (names z))
    exact (distinct false hp).implies ((distinct true hq).implies (duo_eq.select no.negate no))

#print axioms legal
#print axioms graph
end FiniteDrawing.Compile.Serial
