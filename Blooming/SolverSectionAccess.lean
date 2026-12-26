import SolverSectionTerms
import SolverBoxSyntax

namespace Bridge.Workspace.SectionTerms
open Complexity LeanCanny.ETR FiniteDrawing.FiniteZero FiniteDrawing.FiniteZero.Sweep
open Boundary.Syntax (env slot total total_eval env_low env_space)
open BoxSyntax (square minus square_eval minus_eval params vars DataP Spatial base)
open Emit (ones)

open BoxSyntax (square_space minus_space params_space)
variable {X : Type} {s : X → Word} {n : X → ℕ} {P t Q u : X → Term}

theorem distance_space (hn : Space s (fun x => ones (n x))) :
    Space s (fun x => (distance (n x)).toData.toBits) := by
  have off := (params_space (hn.unaryAdd hn) (Space.unaryConst s 1)).unarySucc
  apply Boundary.Syntax.total_space (f:=fun x => delta (n x)) hn
  intro Y v x i ctx hi
  have a := off.lift x ctx
  have b := hn.lift x ctx
  exact square_space (minus_space (a.unaryAdd hi).variableTerm
    (a.unaryAdd (b.unaryAdd hi)).variableTerm)

theorem restrict_space (hn : Space s (fun x => ones (n x)))
    (hP : Space s (fun x => (P x).toData.toBits)) (ht : Space s (fun x => (t x).toData.toBits)) :
    Space s (fun x => (restrict (n x) (P x) (t x)).toData.toBits) :=
  (square_space hP).addTerm (square_space (minus_space ht
    (hn.unaryAdd hn).unarySucc.unarySucc.variableTerm))

theorem pair_space (hn : Space s (fun x => ones (n x)))
    (hP : Space s (fun x => (P x).toData.toBits)) (ht : Space s (fun x => (t x).toData.toBits))
    (hQ : Space s (fun x => (Q x).toData.toBits)) (hu : Space s (fun x => (u x).toData.toBits)) :
    Space s (fun x => (pair (n x) (P x) (t x) (Q x) (u x)).toData.toBits) :=
  (restrict_space hn hP ht).addTerm (restrict_space hn hQ hu)

#print axioms distance_space
#print axioms pair_space
end Bridge.Workspace.SectionTerms
