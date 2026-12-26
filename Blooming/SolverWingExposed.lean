import SolverWingChain

namespace TriangleTree.Balance.Chain
noncomputable section

variable {n : ℕ} (C : Chain n) {i j : ℕ} {t : ℝ}

theorem compare_next (hi : i+1 < n) (t : ℝ) :
    C.atTime i t - C.atTime (i+1) t =
    (C.slope (i+1) - C.slope i) * (t - C.time (i+1)) := by
  have e := (C.meets (Nat.lt_of_succ_lt hi)).trans (C.touches hi.le).symm
  unfold atTime at *
  linarith only [e]

theorem before (hi : i+1 < n) (h : t < C.time (i+1)) :
    C.atTime i t < C.atTime (i+1) t := by
  apply sub_neg.mp
  rw [C.compare_next hi]
  exact mul_neg_of_pos_of_neg (sub_pos.mpr (C.steeper hi)) (sub_neg.mpr h)

theorem after_vertex (hi : i+1 < n) (h : C.time (i+1) < t) :
    C.atTime (i+1) t < C.atTime i t := by
  apply sub_pos.mp
  rw [C.compare_next hi]
  exact mul_pos (sub_pos.mpr (C.steeper hi)) (sub_pos.mpr h)

theorem later (ij : i < j) (jn : j < n) (h : t < C.time (i+1)) :
    C.atTime i t < C.atTime j t := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases (Nat.le_of_lt_succ ij).eq_or_lt with e|lt
    · subst j
      exact C.before jn h
    · exact (ih lt (by omega)).trans
        (C.before jn (h.trans (C.increasing (Nat.succ_lt_succ lt) jn.le)))

theorem earlier (ji : j < i) (hi : i < n) (h : C.time i < t) :
    C.atTime i t < C.atTime j t := by
  induction i with
  | zero => omega
  | succ i ih =>
    rcases (Nat.le_of_lt_succ ji).eq_or_lt with e|lt
    · subst j
      exact C.after_vertex hi h
    · exact (C.after_vertex hi h).trans
        (ih lt (by omega) ((C.increasing (Nat.lt_succ_self i) hi.le).trans h))

theorem exposed (hi : i < n) (hj : j < n) (ne : i ≠ j)
    (l : C.time i < t) (r : t < C.time (i+1)) : C.atTime i t < C.atTime j t := by
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact C.later lt hj r
  · exact C.earlier lt hi l

theorem crease (hi : i+1 < n) : C.atTime i t = C.atTime (i+1) t ↔ t = C.time (i+1) := by
  rw [← sub_eq_zero,C.compare_next hi,mul_eq_zero,or_iff_right (sub_pos.mpr (C.steeper hi)).ne',
    sub_eq_zero]

#print axioms exposed
#print axioms crease
end
end TriangleTree.Balance.Chain
