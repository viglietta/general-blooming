import Thick
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

namespace SaddleKin
noncomputable section
open Real

theorem sin_multiple (x : ℝ) (n : ℕ) : |sin (n*x)| ≤ n * |sin x| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,sin_add,add_mul,one_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans ih
    · rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)

theorem small_atan {x : ℝ} (h : |x| ≤ 1/50) : |arctan x| ≤ π/72 := by
  have m : |sin (12 * (π/72))| ≤ 12 * |sin (π/72)| := by
    simpa using sin_multiple (π/72) 12
  rw [show 12*(π/72) = π/6 by ring,sin_pi_div_six,abs_of_pos (by norm_num : (0:ℝ)<1/2),
    abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos]))] at m
  have aux : ∀ y, y ≤ 1/50 → arctan y ≤ π/72 := by
    intro y hy
    by_contra! bad
    have a := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos] : -(π/2) ≤ π/72)
      (arctan_lt_pi_div_two y).le bad.le
    have den : 1 ≤ √(1 + y^2) := by
      have t := sq_sqrt (show 0 ≤ 1+y^2 by positivity)
      nlinarith [sqrt_nonneg (1+y^2)]
    rw [sin_arctan,le_div_iff₀ (by linarith)] at a
    nlinarith
  have ⟨lo,hi⟩ := abs_le.mp h
  rw [abs_le,neg_le,← arctan_neg]
  exact ⟨aux _ (by linarith), aux _ hi⟩

def angle (d : V) (c t : ℝ) :=
  π/2 + (2*arctan (√(sq d)*t) - arctan (c/√(sq d)))

theorem angle_continuous (d : V) (c : ℝ) : Continuous (angle d c) := by
  unfold angle
  fun_prop

theorem angle_mono (d : V) (c : ℝ) : Monotone (angle d c) := by
  intro x y h
  unfold angle
  have k := arctan_strictMono.monotone (mul_le_mul_of_nonneg_left h (sqrt_nonneg (sq d)))
  linarith
