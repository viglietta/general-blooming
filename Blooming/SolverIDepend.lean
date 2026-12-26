import SolverPigeon
import SolverIDegree

namespace FiniteDrawing.FiniteZero

def coeffBound (N H : ℕ) :=
  (2*((N^2+1)*(N+1))*H+1)^((N^2+N+1)*N)

theorem dependence_bound {X Y : Type} [Fintype Y] (N H : ℕ) (g : Y → X → ℝ)
    (bound : Fintype.card Y ≤ (N^2+N+1)*N)
    (v : Fin (N^2+1) → Fin (N+1) → X → ℝ)
    (inc : ∀ a b, Rep g H (v a b)) :
    ∃ c : Fin (N^2+1) → Fin (N+1) → ℤ, (∃ a b, c a b ≠ 0) ∧
      (∀ a b, (c a b).natAbs ≤ coeffBound N H) ∧
      ∀ x, (∑ a, ∑ b, (c a b : ℝ) * v a b x) = 0 := by
  classical
  let A := Fin (N^2+1) × Fin (N+1)
  have card : Fintype.card A = (N^2+1)*(N+1) := by simp [A]
  have lt : Fintype.card Y < Fintype.card A := by
    rw [card,show (N^2+1)*(N+1) = (N^2+N+1)*N+1 by ring]
    exact Nat.lt_succ_of_le bound
  have chooseRep (u : A) : ∃ t : Y → ℤ, (∀ y, (t y).natAbs ≤ H) ∧
      ∀ x, v u.1 u.2 x = ∑ y, (t y : ℝ) * g y x := inc _ _
  choose t ht et using chooseRep
  obtain ⟨c,⟨⟨a,b⟩,ne⟩,cost,rel⟩ := small_kernel t ht lt
  refine ⟨fun i j => c (i,j),⟨a,b,ne⟩,fun i j => ?_,fun x => ?_⟩
  · apply (cost (i,j)).trans
    rw [card]
    exact Nat.pow_le_pow_right (by omega) bound
  suffices (∑ u : A, (c u : ℝ) * v u.1 u.2 x) = 0 by
    simpa only [A,Fintype.sum_prod_type] using this
  simp only [et,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro y _
  simp only [← mul_assoc,← Finset.sum_mul]
  have zero : (∑ i, (c i : ℝ) * (t i y : ℝ)) = 0 := by exact_mod_cast rel y
  rw [zero,zero_mul]

#print axioms dependence_bound
end FiniteDrawing.FiniteZero
