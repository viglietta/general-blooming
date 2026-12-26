import SolverTriangularTensorLaw

namespace Bridge.Workspace.Triangular.Tensor
open Finset FiniteDrawing.FiniteZero
noncomputable section

def cost (n B E : ℕ) := B+n*(E*B)

variable {k n m B E R : ℕ} {d : ℕ → ℕ} {e : Rows ℕ}
    {P : (Fin k → ℝ) → Rows ℝ} {Q : (Fin k → ℝ) → ℕ → ℝ}

theorem block_degree {p : (Fin k → ℝ) → ℕ → ℝ} {e : ℕ}
    (hp : RowDegree B p) (le : e ≤ E) (d m i j : ℕ) :
    Degree (E*B) (fun z => block m E d e (p z) i j) := by
  have h := (pow_deg (hp d) (E-e)).mul ((comp_deg hp d).power_deg m e i j)
  rwa [← Nat.add_mul,Nat.sub_add_cancel le] at h

theorem tensor_degree (hp : ∀ j < n, RowDegree B (fun z => P z j))
    {e : ℕ → ℕ} (le : ∀ j < n, e j ≤ E) (d : ℕ → ℕ) (m : ℕ) :
    MatrixDegree (n*(E*B)) (fun z => tensor n m E d e (P z)) := by
  intro i j
  induction n with
  | zero =>
    simp only [tensor,range_zero,prod_empty,Nat.zero_mul]
    exact Degree.const _
  | succ n ih =>
    have h := ih (fun l hl => hp l (Nat.lt_succ_of_lt hl)) (fun l hl => le l (Nat.lt_succ_of_lt hl))
    simp only [tensor,prod_range_succ,Nat.succ_mul]
    exact h.mul (block_degree (hp n (Nat.lt_succ_self _)) (le n (Nat.lt_succ_self _)) _ _ _ _)

theorem matrix_degree (hp : ∀ j < n, RowDegree B (fun z => P z j)) (hq : RowDegree B Q)
    (le : ∀ l < R, ∀ j < n, e l j ≤ E) (d : ℕ → ℕ) (m : ℕ) :
    MatrixDegree (cost n B E) (fun z => matrix n m E R d e (P z) (Q z)) := by
  intro i j
  apply sum_deg (fun l z => Q z l * tensor n m E d (e l) (P z) i j)
  exact fun l hl => (hq l).mul (tensor_degree hp (le l hl) d m i j)

theorem matrix_integral (hp : ∀ j, IntegralRow (fun z => P z j)) (hq : IntegralRow Q)
    (n m E R : ℕ) (d : ℕ → ℕ) (e : Rows ℕ) :
    Integral (fun z => matrix n m E R d e (P z) (Q z)) := by
  intro t
  choose p he using fun j => hp j t
  obtain ⟨q,eq⟩ := hq t
  refine ⟨intMatrix n m E R d e p q,?_⟩
  dsimp only
  rw [eq,show P (points t) = fun j => castRow (p j) from funext he,matrix_cast]

theorem law (hp : ∀ j < n, RowDegree B (fun z => P z j)) (hq : RowDegree B Q)
    (ip : ∀ j, IntegralRow (fun z => P z j)) (iq : IntegralRow Q)
    (le : ∀ l < R, ∀ j < n, e l j ≤ E) (cap : ∀ j < n, d j ≤ 2^m)
    (pos : ∀ j < n, 0 < d j)
    (z : Fin k → ℝ) (x : ℕ → ℝ)
    (roots : ∀ j < n, Thom.value (d j) (P z j) (x j) = 0) :
    ∑ l ∈ range (2^(m*n)+1), char (m*n) (matrix n m E R d e (P z) (Q z)) l *
      (scale n E d (P z) * test n R e (Q z) x) ^ (2^(m*n)-l) = 0 :=
  (matrix_degree hp hq le d m).eigen_law (matrix_integral ip iq _ _ _ _ _ _) z
    (test_eigen cap le roots _) (unit pos m _)

#print axioms law
end
end Bridge.Workspace.Triangular.Tensor
