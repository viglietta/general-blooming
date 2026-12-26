import SolverTriangularTensorRoot

namespace Bridge.Workspace.Triangular.Tensor
open Finset FiniteDrawing.FiniteZero
noncomputable section

def test (n R : ℕ) (e : Rows ℕ) (q x : ℕ → ℝ) :=
  ∑ l ∈ range R, q l * Polar.mon n x (e l)

def matrix (n m E R : ℕ) (d : ℕ → ℕ) (e : Rows ℕ) (p : Rows ℝ) (q : ℕ → ℝ) (i j : ℕ) :=
  ∑ l ∈ range R, q l * tensor n m E d (e l) p i j

def intTensor (n m E : ℕ) (d e : ℕ → ℕ) (p : Rows ℤ) (i j : ℕ) :=
  ∏ l ∈ range n, p l (d l) ^ (E-e l) * Walk.pow m (comp (d l) (p l)) (e l)
    (Radix.get (2^m) i l) (Radix.get (2^m) j l)

def intMatrix (n m E R : ℕ) (d : ℕ → ℕ) (e : Rows ℕ) (p : Rows ℤ) (q : ℕ → ℤ) (i j : ℕ) :=
  ∑ l ∈ range R, q l * intTensor n m E d (e l) p i j

theorem matrix_cast (n m E R : ℕ) (d : ℕ → ℕ) (e : Rows ℕ) (p : Rows ℤ) (q : ℕ → ℤ) :
    matrix n m E R d e (fun i => castRow (p i)) (castRow q) =
      castMat (intMatrix n m E R d e p q) := by
  funext i j
  simp only [matrix,tensor,block,comp_cast,power_cast]
  simp only [castMat,intMatrix,intTensor,castRow,Int.cast_sum,Int.cast_mul,Int.cast_prod,Int.cast_pow]

variable {n m E R : ℕ} {d : ℕ → ℕ} {e : Rows ℕ}
    {p : Rows ℝ} {q x : ℕ → ℝ}

theorem test_eigen (cap : ∀ j < n, d j ≤ 2^m) (bound : ∀ l < R, ∀ j < n, e l j ≤ E)
    (roots : ∀ j < n, Thom.value (d j) (p j) (x j) = 0) (q : ℕ → ℝ) :
    Eigen (m*n) (matrix n m E R d e p q) (scale n E d p * test n R e q x) (vector n m d x) := by
  intro i hi
  simp only [matrix,test,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun l hl => ?_
  rw [← mul_sum,eigen cap (bound l (mem_range.mp hl)) roots i hi]
  ring

#print axioms test_eigen
#print axioms matrix_cast
end
end Bridge.Workspace.Triangular.Tensor
