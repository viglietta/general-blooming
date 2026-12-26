import SolverDegree

namespace Bridge.Workspace.Walk
open Finset

theorem flat_ne (M N : ℕ) (c : ℕ → ℤ) (h : ∃ j < (M+1)*(N+1), c j ≠ 0) :
    ∃ a : Fin (M+1), ∃ b : Fin (N+1), c (a.val*(N+1)+b.val) ≠ 0 := by
  obtain ⟨j,hj,e⟩ := h
  have pos := Nat.succ_pos N
  refine ⟨⟨j / (N+1),(Nat.div_lt_iff_lt_mul pos).mpr hj⟩,⟨j % (N+1),Nat.mod_lt _ pos⟩,?_⟩
  dsimp only
  rw [Nat.div_add_mod']
  exact e

theorem flat_sum {R : Type} [AddCommMonoid R] (m n : ℕ) (p : ℕ → R) :
    (∑ a : Fin m, ∑ b : Fin n, p (a.val*n+b.val)) = ∑ j ∈ range (m*n), p j := by
  have blocks (k : ℕ) :
      (∑ a ∈ range k, ∑ b ∈ range n, p (a*n+b)) = ∑ j ∈ range (k*n), p j := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ,Nat.succ_mul,sum_range_add,ih]
  rw [Fin.sum_univ_eq_sum_range (fun a => ∑ b : Fin n, p (a*n+b.val)),← blocks]
  apply sum_congr rfl
  intro a _
  exact Fin.sum_univ_eq_sum_range (fun b => p (a*n+b)) _

theorem flat_relation (M N rows : ℕ) (c : ℕ → ℤ) (A : ℕ → ℕ → ℤ) (g : ℕ → ℝ)
    (v : Fin (M+1) → Fin (N+1) → ℝ)
    (h : ∀ i < rows, ∑ j ∈ range ((M+1)*(N+1)), A i j * c j = 0)
    (e : ∀ a b, v a b = ∑ i ∈ range rows, (A i (a.val*(N+1)+b.val) : ℝ) * g i) :
    ∑ a, ∑ b, (c (a.val*(N+1)+b.val) : ℝ) * v a b = 0 := by
  simp_rw [e]
  rw [flat_sum (M+1) (N+1) (fun j => (c j : ℝ) * ∑ i ∈ range rows, (A i j : ℝ) * g i)]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i hi
  have z : (∑ j ∈ range ((M+1)*(N+1)), A i j * c j : ℤ) = 0 :=
    h i (mem_range.mp hi)
  have scaled := congrArg (fun t : ℤ => (t : ℝ) * g i) z
  simp only [Int.cast_sum,Int.cast_mul,sum_mul,Int.cast_zero,zero_mul] at scaled
  refine (sum_congr rfl ?_).trans scaled
  intro j _
  ac_rfl

#print axioms flat_ne
#print axioms flat_sum
#print axioms flat_relation
end Bridge.Workspace.Walk
