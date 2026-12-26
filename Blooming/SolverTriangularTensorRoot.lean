import SolverTriangularScale
import SolverTensor
import SolverTensorAddress

namespace Bridge.Workspace.Triangular.Tensor
open Finset FiniteDrawing.FiniteZero
noncomputable section

abbrev Rows (R : Type) := ℕ → ℕ → R

def scale (n E : ℕ) (d : ℕ → ℕ) (p : Rows ℝ) :=
  ∏ j ∈ range n, p j (d j) ^ E

def vector (n m : ℕ) (d : ℕ → ℕ) (x : ℕ → ℝ) (i : ℕ) :=
  ∏ j ∈ range n, vec (d j) (x j) (Radix.get (2^m) i j)

def block (m E d e : ℕ) (p : ℕ → ℝ) (i j : ℕ) :=
  p d ^ (E-e) * power m (comp d p) e i j

def tensor (n m E : ℕ) (d e : ℕ → ℕ) (p : Rows ℝ) (i j : ℕ) :=
  ∏ l ∈ range n, block m E (d l) (e l) (p l)
    (Radix.get (2^m) i l) (Radix.get (2^m) j l)

variable {n m E : ℕ} {d e : ℕ → ℕ} {p : Rows ℝ} {x : ℕ → ℝ}

theorem unit (pos : ∀ j < n, 0 < d j) (m : ℕ) (x : ℕ → ℝ) :
    vector n m d x 0 = 1 := by
  refine prod_eq_one fun j hj => ?_
  simp [Radix.get,vec,pos j (mem_range.mp hj)]

theorem block_eigen {d e : ℕ} {p : ℕ → ℝ} {x : ℝ}
    (cap : d ≤ 2^m) (bound : e ≤ E) (root : Thom.value d p x = 0) :
    Eigen m (block m E d e p) (p d ^ E * x^e) (vec d x) := by
  intro i hi
  simp only [block,mul_assoc,← mul_sum]
  rw [(comp_eigen cap root).power_eval _ _ hi,mul_pow]
  calc
    _ = (p d ^ (E-e) * p d ^ e) * x ^ e * vec d x i := by ring
    _ = _ := by rw [← pow_add,Nat.sub_add_cancel bound,mul_assoc]

theorem eigen (cap : ∀ j < n, d j ≤ 2^m) (bound : ∀ j < n, e j ≤ E)
    (roots : ∀ j < n, Thom.value (d j) (p j) (x j) = 0) :
    Eigen (m*n) (tensor n m E d e p) (scale n E d p * Polar.mon n x e) (vector n m d x) := by
  intro i _
  let F (j l : ℕ) :=
    block m E (d j) (e j) (p j) (Radix.get (2^m) i j) l * vec (d j) (x j) l
  have h : (∑ u ∈ range (2^(m*n)), tensor n m E d e p i u * vector n m d x u) =
      ∏ j ∈ range n, ∑ l ∈ range (2^m), F j l := by
    rw [← Grid.sum_grid,pow_mul]
    simp only [F,tensor,vector,prod_mul_distrib]
  rw [h,scale,Polar.mon,vector,← prod_mul_distrib,← prod_mul_distrib]
  refine prod_congr rfl fun j hj => ?_
  have lt := mem_range.mp hj
  exact block_eigen (cap j lt) (bound j lt) (roots j lt) _ (Nat.mod_lt _ (Nat.two_pow_pos _))

#print axioms eigen
end
end Bridge.Workspace.Triangular.Tensor
