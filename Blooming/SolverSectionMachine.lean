import SolverSectionPlacement

namespace Bridge.Workspace.SectionTerms
open Bridge.GateInit Complexity LeanCanny.ETR FiniteDrawing.FiniteZero FiniteDrawing.FiniteZero.Sweep
open Boundary.Syntax (env slot total total_eval env_low env_space)
open BoxSyntax (square minus square_eval minus_eval params vars DataP Spatial base)
open Emit (ones)

variable {X : Type} {s : X → Word} {n d offset : X → ℕ} {P t : X → Term}

theorem applyAt_space (hn : Space s (fun x => ones (n x))) (hd : Space s (fun x => ones (d x)))
    (ho : Space s (fun x => ones (offset x))) (hp : Space s (fun x => (P x).toData.toBits)) :
    Space s (fun x => (applyAt (n x) (d x) (offset x) (P x)).toData.toBits) := by
  apply hp.replaceTerm (v:=fun x => slotTerm (n x) (d x) (offset x))
  intro Y u x i ctx hi
  have a := (hd.unarySucc.lift x ctx).unaryAdd ((ho.lift x ctx).unaryAdd hi)
  have le := (Short.ofUnary hi).lt_bit (Short.ofUnary (hn.lift x ctx))
  have zero : Space u (fun _ => (Term.const 0).toData.toBits) := Space.poly (const_poly _)
  apply (le.cond a.variableTerm zero).change
  intro y
  by_cases h : i y < n (x y) <;> simp [slotTerm,h,slot]

theorem first_space (hn : Space s (fun x => ones (n x)))
    (hp : Space s (fun x => (P x).toData.toBits)) :
    Space s (fun x => (first (n x) (P x)).toData.toBits) :=
  applyAt_space hn (BoxSyntax.params_space hn (Space.unaryConst s 0)) (Space.unaryConst s 0) hp

theorem both_space (hn : Space s (fun x => ones (n x)))
    (hp : Space s (fun x => (P x).toData.toBits)) (ht : Space s (fun x => (t x).toData.toBits)) :
    Space s (fun x => (both (n x) (P x) (t x)).toData.toBits) := by
  have d := BoxSyntax.params_space (hn.unaryAdd hn) (Space.unaryConst s 1)
  have z := Space.unaryConst s 0
  exact pair_space hn (applyAt_space hn d z hp) (applyAt_space hn d z ht)
    (applyAt_space hn d hn hp) (applyAt_space hn d hn ht)

#print axioms first_space
#print axioms both_space
end Bridge.Workspace.SectionTerms
