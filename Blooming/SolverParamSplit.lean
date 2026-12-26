import SolverPolarDefs
import SolverTensor
import CannyProblem

namespace Bridge.Workspace.Param
open Finset Rewrite LeanCanny.ETR
noncomputable section

def coeff {k : ℕ} (M : ℕ) (c : Polar.Table) (p : Fin k → ℝ) (a b : ℕ) : ℝ :=
  ∑ u ∈ range ((M+1)^k), (c (a*(M+1)^k+u) b : ℝ) *
    ∏ j ∈ range k, Formula.extend p j ^ digits M u j

theorem coeff_cont (k M : ℕ) (c : Polar.Table) (a b : ℕ) :
    Continuous (fun p : Fin k → ℝ => coeff M c p a b) := by
  apply continuous_finsetSum
  intro u _
  apply continuous_const.mul
  refine continuous_finsetProd (f := fun j (p : Fin k → ℝ) => Formula.extend p j ^ digits M u j) (range k) ?_
  intro j hj
  simp only [Formula.extend,dite_eq_left (mem_range.mp hj)]
  exact (continuous_apply _).pow _

theorem split_row {k : ℕ} (M : ℕ) (c : Polar.Table) (p : Fin k → ℝ) (t : ℝ)
    (T : ℕ → ℝ) (low : ∀ j : Fin k, T j.val = p j) (high : T k = t) (b : ℕ) :
    Polar.row (k+1) M c T b = ∑ a ∈ range (M+1), coeff M c p a b * t^a := by
  rw [Polar.row,pow_succ',Grid.sum_blocks]
  refine sum_congr rfl fun a ha => ?_
  rw [coeff,sum_mul]
  refine sum_congr rfl fun u hu => ?_
  rw [mul_assoc]
  apply congrArg (_ * ·)
  have r := Grid.prod_block (M+1) k a u (mem_range.mp ha) (mem_range.mp hu)
    (fun j i => T j ^ i)
  rw [high] at r
  refine r.trans ?_
  apply congrArg (· * t^a)
  refine prod_congr rfl fun j hj => ?_
  have h := mem_range.mp hj
  simp only [digits,Formula.extend,dite_eq_left h,show T j = p ⟨j,h⟩ from low ⟨j,h⟩]

theorem split_H {k : ℕ} (M N : ℕ) (c : Polar.Table) (p : Fin k → ℝ) (t y : ℝ)
    (T : ℕ → ℝ) (low : ∀ j : Fin k, T j.val = p j) (high : T k = t) :
    Polar.H (k+1) M N c 0 T y =
      ∑ a ∈ range (M+1), ∑ b ∈ range (N+1), coeff M c p a b * t^a * y^b := by
  change (∑ b ∈ range (N+1), Polar.row (k+1) M c T b * y^b) = _
  simp_rw [split_row M c p t T low high,sum_mul]
  rw [sum_comm]

structure Leading (k M N : ℕ) (c : Polar.Table) (a b : ℕ) : Prop where
  left : a ≤ M
  right : b ≤ N
  nz : ∃ u < (M+1)^k, c (a*(M+1)^k+u) b ≠ 0
  above : ∀ p : Fin k → ℝ, ∀ i ≤ M, ∀ j ≤ N, a < i ∨ a = i ∧ b < j → coeff M c p i j = 0

#print axioms coeff_cont
#print axioms split_H
end
end Bridge.Workspace.Param
