import SolverTriangularProject

noncomputable section
namespace TriangleTree.SmallTest
open Finset Bridge.Workspace Bridge.Workspace.Triangular.BoxCut
open FiniteDrawing.FiniteZero.Thom
open scoped Classical
set_option maxHeartbeats 200000

def weight (x : ℝ) := |x| + |1/x|
def cost (n : ℕ) (f : ℕ → ℝ) := ∑ i ∈ range (n+1), weight (f i)

theorem weight_nn (x : ℝ) : 0 ≤ weight x := add_nonneg (abs_nonneg _) (abs_nonneg _)
theorem cost_nn (n : ℕ) (f : ℕ → ℝ) : 0 ≤ cost n f :=
  sum_nonneg (fun i _ => weight_nn (f i))

variable {n j : ℕ} {f : ℕ → ℝ} {t : ℝ}

theorem lead (a : j ≤ n) (e : f j ≠ 0) : 1 ≤ |f j| * cost n f := by
  have k : |1/f j| ≤ cost n f :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans
      (single_le_sum (f:=fun i => weight (f i)) (fun i _ => weight_nn _)
        (mem_range.mpr (Nat.lt_succ_of_le a)))
  calc
    _ = |f j| * |1/f j| := by rw [← abs_mul,one_div,mul_inv_cancel₀ e,abs_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left k (abs_nonneg _)

theorem tail (a : j ≤ n) (p : 0 < t) (u : t ≤ 1) (lo : ∀ i < j, f i = 0)
    (z : value n f t = 0) : |f j| ≤ cost n f * t := by
  let s := (range (n+1)).erase j
  have eq : (∑ i ∈ s, f i * t^i) = -(f j*t^j) := by
    rw [eq_neg_iff_add_eq_zero]
    exact (sum_erase_add _ (fun i => f i * t^i)
      (mem_range.mpr (Nat.lt_succ_of_le a))).trans z
  have sub : s ⊆ range (n+1) := erase_subset _ _
  apply le_of_mul_le_mul_right _ (pow_pos p j)
  rw [mul_assoc,← pow_succ',← abs_of_pos (pow_pos p j),← abs_mul,← abs_neg,← eq]
  refine (abs_sum_le_sum_abs _ s).trans ?_
  unfold cost
  rw [sum_mul]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ =>
    mul_nonneg (weight_nn _) (pow_pos p _).le))
  apply sum_le_sum
  intro i hi
  have d := (mem_erase.mp hi).1
  rcases lt_or_gt_of_ne d with k|k
  · simp only [lo _ k,zero_mul,abs_zero]
    exact mul_nonneg (weight_nn _) (pow_pos p _).le
  rw [abs_mul,abs_of_pos (pow_pos p i)]
  exact mul_le_mul (le_add_of_nonneg_right (abs_nonneg _))
    (pow_le_pow_of_le_one p.le u k) (pow_pos p i).le (weight_nn _)

end TriangleTree.SmallTest
