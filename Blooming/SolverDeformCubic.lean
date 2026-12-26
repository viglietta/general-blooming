import ShellEdges

noncomputable section
namespace TriangleTree.Deform
open SaddleShell (Point)
open scoped NNReal Classical
open Metric Set
set_option maxHeartbeats 240000

namespace Cubic

def size (a b c d : ℝ) := |a|+|b|+|c|+|d|
def cost (a b c d : ℝ) := 1 + size a b c d * size a⁻¹ b⁻¹ c⁻¹ d⁻¹

variable {a b c d s : ℝ}

theorem nonneg (a b c d : ℝ) : 0 ≤ size a b c d := by unfold size; positivity

theorem one (a b c d : ℝ) : 1 ≤ cost a b c d :=
  le_add_of_nonneg_right (mul_nonneg (nonneg ..) (nonneg ..))

theorem smaller (p : 0 < s) (h : s * cost a b c d < 1) : s < 1 :=
  lt_of_le_of_lt (le_mul_of_one_le_right p.le (one ..)) h

theorem lower (p : 0 < s) (h : s * cost a b c d < 1) {x : ℝ} (e : x ≠ 0)
    (B : |x⁻¹| ≤ size a⁻¹ b⁻¹ c⁻¹ d⁻¹) : s * size a b c d < |x| := by
  have v := mul_le_mul_of_nonneg_left B (mul_nonneg p.le (nonneg a b c d))
  rw [abs_inv,← div_eq_mul_inv] at v
  apply (div_lt_one (abs_pos.mpr e)).mp
  refine v.trans_lt ?_
  unfold cost at h
  linarith only [p,h]

theorem tail_bound (b c d : ℝ) (p : 0 < s) (h : s < 1) :
    |b+s*(c+s*d)| ≤ |b|+|c|+|d| := by
  have mul (x : ℝ) : |s*x| ≤ |x| := by
    rw [abs_mul,abs_of_pos p]
    exact mul_le_of_le_one_left (abs_nonneg _) h.le
  linarith only [abs_add_le b (s*(c+s*d)),mul (c+s*d),abs_add_le c (s*d),mul d]

theorem head (p : 0 < s) (h : s * cost a b c d < 1) {x y : ℝ}
    (B : |x⁻¹| ≤ size a⁻¹ b⁻¹ c⁻¹ d⁻¹) (L : |y| ≤ size a b c d)
    (z : x+s*y = 0) : x = 0 := by
  by_contra e
  have t := lower p h e B
  have u : |x| = s*|y| := by rw [eq_neg_of_add_eq_zero_left z,abs_neg,abs_mul,abs_of_pos p]
  exact (not_le.mpr t) (u.trans_le (mul_le_mul_of_nonneg_left L p.le))

#print axioms head
end Cubic
end TriangleTree.Deform
