import SolverAxisFamily
import SolverSectionCuts

namespace Bridge.Workspace.Param
open LeanCanny.ETR FiniteDrawing.FiniteZero Boundary Complexity
open Emit (ones)
noncomputable section

open BoxSyntax (square minus square_eval minus_eval)
open SectionTerms (locus onVector applyAt placed applyAt_space)
open Sweep (fiber)
open Set

def sliceTerm (n : ℕ) (P h : Term) :=
  (square (applyAt n 1 0 P)).add (square (minus (applyAt n 1 0 h) (.var 0)))

def sliceCost (n : ℕ) (P h : Term) (v : ℝ) (z : Fin n → ℝ) :=
  onVector n P z ^ 2 + (onVector n h z - v)^2

theorem slice_eval (n : ℕ) (P h : Term) (p : Fin 1 → ℝ) (t : ℝ) (x : Fin n → ℝ) (y : ℝ) :
    (sliceTerm n P h).eval (Syntax.env p t x y) = sliceCost n P h (p 0) x := by
  have eq (f : Term) := placed (offset:=0) p t x y f x (by omega) (by intro i; simp)
  rw [sliceTerm,Term.eval,square_eval,square_eval,minus_eval,eq,eq,Term.eval,
    show Syntax.env p t x y 0 = p 0 from Syntax.env_low p t x y 0]
  rfl

theorem slice_zero (n : ℕ) (P h : Term) (v : ℝ) :
    {x | sliceCost n P h v x = 0} = fiber (locus n P) (onVector n h) v := by
  ext x
  simp [sliceCost,add_eq_zero_iff_of_nonneg (sq_nonneg (onVector n P x)) (sq_nonneg (onVector n h x - v)),sub_eq_zero,
    fiber,locus]

def budget (n : ℕ) (P h : Term) := (sliceTerm n P h).toData.size + 2

theorem slice_degree (n : ℕ) (P h : Term) (v : ℝ) :
    FiniteDrawing.FiniteZero.Degree (budget n P h) (sliceCost n P h v) := by
  let w := fun x : Fin n → ℝ => Syntax.env (fun _ : Fin 1 => v) 0 x 0
  have low (i : ℕ) : FiniteDrawing.FiniteZero.Degree 1 (fun x => w x i) := by
    unfold w Syntax.env Formula.extend Syntax.extend
    split_ifs <;> first | exact .coord _ | exact (FiniteDrawing.FiniteZero.Degree.const _).raise (by decide)
  have e := Syntax.substitute (Syntax.base_degree (sliceTerm n P h)) low
  simp only [w,slice_eval] at e
  exact e.raise (Nat.le_add_right _ _)

variable {X : Type} {s : X → Word} {n : X → ℕ} {P h : X → Term}

theorem slice_space (hn : Space s (fun x => ones (n x)))
    (hp : Space s (fun x => (P x).toData.toBits)) (hh : Space s (fun x => (h x).toData.toBits)) :
    Space s (fun x => (sliceTerm (n x) (P x) (h x)).toData.toBits) := by
  have o := Space.unaryConst s 1
  have z := Space.unaryConst s 0
  exact (BoxSyntax.square_space (applyAt_space hn o z hp)).addTerm
    (BoxSyntax.square_space (BoxSyntax.minus_space (applyAt_space hn o z hh) z.variableTerm))

#print axioms slice_space
#print axioms slice_degree

end
end Bridge.Workspace.Param
