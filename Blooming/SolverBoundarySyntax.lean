import SolverBoundarySyntaxTotal
import SolverBoundarySyntaxDegree

namespace FiniteDrawing.FiniteZero.Boundary.Syntax
open LeanCanny LeanCanny.ETR

open Complexity Bridge.Workspace Bridge.GateInit
open Bridge.Emit (ones)

variable {X : Type} {s : X → Word} {k n d i : X → ℕ} {f : X → Term}

theorem factor_space (hd : Space s (fun x => ones (d x))) :
    Space s (fun x => (factor (d x)).toData.toBits) := by
  have two := Space.unaryConst s 2
  apply total_space (f:=fun _ _ => .const 1) ((two.unaryMul hd).unaryAdd two)
  intro Y u x i hx hi
  exact Space.poly (const_poly (Term.const 1).toData.toBits)

theorem sum_space (hk : Space s (fun x => ones (k x))) (hn : Space s (fun x => ones (n x)))
    (hf : Space s (fun x => (f x).toData.toBits)) :
    Space s (fun x => (total (contribution (k x) (f x)) (n x)).toData.toBits) := by
  apply total_space (f:=fun x => contribution (k x) (f x)) hn
  intro Y u x j hx hj
  have addr : Space u (fun y => ones (slot (k (x y)) (j y))) :=
    (hk.unarySucc.lift x hx).unaryAdd hj
  exact addr.variableTerm.mulTerm
    (Space.diffTerm (p:=fun y => f (x y)) (hf.lift x hx) (Short.ofUnary addr))

theorem rhs_space (hk : Space s (fun x => ones (k x))) (hn : Space s (fun x => ones (n x)))
    (hd : Space s (fun x => ones (d x))) (hf : Space s (fun x => (f x).toData.toBits))
    (hi : Short s i) :
    Space s (fun x => (rhs (k x) (n x) (d x) (f x) (i x)).toData.toBits) := by
  have neg : Space s (fun _ => (Term.const (-1)).toData.toBits) := Space.poly (const_poly _)
  have t := hk.variableTerm
  have addr : Short s (fun x => slot (k x) (i x)) := (Short.ofUnary hk.unarySucc).add hi
  have low := (neg.mulTerm t).mulTerm (hf.diffTerm addr)
  have high := t.mulTerm (((factor_space hd).mulTerm hf).addTerm (neg.mulTerm (sum_space hk hn hf)))
  apply ((hi.lt_bit (Short.ofUnary hn)).cond low high).change
  intro x
  by_cases h : i x < n x <;> simp [rhs,h]

#print axioms rhs_space

end FiniteDrawing.FiniteZero.Boundary.Syntax
