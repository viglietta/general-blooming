import SolverScaledInput
import SolverTriangularSymbolic
import SolverTriangularTensorInput

namespace Bridge.Workspace.Triangular.Tensor.Input
open LeanCanny.ETR Finset Rewrite FiniteDrawing.FiniteZero
open Param.Interp (param spatial sample)
noncomputable section

def scalar (k n D : ℕ) (w : Coefs) (f : Term) (l : ℕ) :=
  Grid.extract (k+2+n) D w (sample (k+2) n D (fun _ => f)) 0 l

def row (k n D : ℕ) (w : Coefs) (f : Term) (z : Fin (k+1) → ℝ) (l : ℕ) :=
  (scalar k n D w f l : ℝ) * Polar.mon (k+1) (Formula.extend z) (param (k+2) n D 0 l)

def lookup (k n D : ℕ) (w : Coefs) (f : Term) (H u l : ℕ) : ℤ :=
  scalar k n D w f l * ∏ j ∈ range (k+1), (digits H u j : ℤ) ^ param (k+2) n D 0 l j

theorem row_grid (k n D : ℕ) (w : Coefs) (f : Term) (H u l : ℕ) :
    row k n D w f (Grid.point Fin.val H u) l = (lookup k n D w f H u l : ℝ) := by
  simp only [row,lookup,Int.cast_mul,Int.cast_prod,Int.cast_pow,Int.cast_natCast]
  refine congrArg ((scalar k n D w f l : ℝ) * ·) ?_
  exact prod_congr rfl fun j hj => by simp [Formula.extend,Grid.point,mem_range.mp hj]

theorem row_degree (k n D : ℕ) (w : Coefs) (f : Term) (l : ℕ) :
    Degree ((k+1)*D) (fun z => row k n D w f z l) := by
  have h : Degree ((k+1)*D) (fun z : Fin (k+1) → ℝ =>
      Polar.mon (k+1) (Formula.extend z) (param (k+2) n D 0 l)) := by
    by_cases small : weight (k+2+n) (digits D l) ≤ D
    · have eq : param (k+2) n D 0 l = digits D l := by
        funext i
        exact ite_eq_left small
      rw [eq]
      exact Symbolic.digit_degree (k+1) D l
    · have eq : param (k+2) n D 0 l = fun _ => 0 := by
        funext i
        exact ite_eq_right small
      simp only [eq,Polar.mon,pow_zero,prod_const_one]
      exact (Degree.const _).raise (Nat.zero_le _)
  unfold row
  simpa only [Nat.zero_add] using (Degree.const (scalar k n D w f l : ℝ)).mul h

def expansion (k n D : ℕ) (w : Coefs) (f : Term) :
    Input k n D ((k+1)*D) ((D+1)^(k+2+n)) where
  e := spatial (k+2) n D 0
  Q := row k n D w f
  T := lookup k n D w f
  degree := row_degree _ _ _ _ _
  grid := row_grid _ _ _ _ _
  bound l _ j hj := Nat.le_of_lt_succ
    (Grid.mono_lt _ D _ (Grid.exponent_weight (k+2+n) D l) (k+2+j) (by omega))

#print axioms row_degree
#print axioms row_grid
end
end Bridge.Workspace.Triangular.Tensor.Input
