import SolverThomInteger

namespace FiniteDrawing.FiniteZero.Thom
noncomputable section

theorem signed_neg (x : ℝ) : signed (-x) = -signed x := by
  rcases lt_trichotomy x 0 with h|rfl|h
  · simp [signed_eq,h,h.ne,not_lt.mpr (neg_pos.mpr h).le]
  · simp [signed_eq]
  · simp [signed_eq,h.ne',not_lt.mpr h.le,neg_neg_iff_pos.mpr h]

theorem signed_pos {x : ℝ} (h : 0 < x) : signed x = 1 := by
  simp [signed_eq,not_lt.mpr h.le,h.ne']

theorem signed_negative {x : ℝ} (h : x < 0) : signed x = -1 := by
  simp [signed_eq,h]

theorem signed_mul (x y : ℝ) : signed (x*y) = signed x * signed y := by
  rcases lt_trichotomy x 0 with a|rfl|a <;> rcases lt_trichotomy y 0 with b|rfl|b
  all_goals try solve | simp [signed_eq]
  · rw [signed_pos (mul_pos_of_neg_of_neg a b),signed_negative a,signed_negative b]
    norm_num
  · rw [signed_negative (mul_neg_of_neg_of_pos a b),signed_negative a,signed_pos b,mul_one]
  · rw [signed_negative (mul_neg_of_pos_of_neg a b),signed_pos a,signed_negative b,one_mul]
  · rw [signed_pos (mul_pos a b),signed_pos a,signed_pos b,one_mul]

theorem signed_square {x : ℝ} (h : x ≠ 0) : signed x * signed x = 1 := by
  rw [← signed_mul]
  exact signed_pos (mul_self_pos.mpr h)

#print axioms signed_mul
end
end FiniteDrawing.FiniteZero.Thom
