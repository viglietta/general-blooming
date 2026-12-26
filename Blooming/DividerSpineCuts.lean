import DividerSpine

noncomputable section
namespace FreeNet.Distributed.DividerSpine

theorem interval_strict (f : ℕ → ℝ) {i j : ℕ} (h : i < j)
    (rise : ∀ k, i ≤ k → k < j → f k < f (k+1)) : f i < f j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with he|he
    · subst j; exact rise _ (le_refl _) h
    exact (ih he (fun _ l u => rise _ l (by omega))).trans (rise j he.le (by omega))

namespace Chain
variable (C : Chain) {i j : ℕ} {u : ℝ}

theorem step_pos (h : i < C.n) : 0 < step C.I i := by linarith [C.regular _ h]
theorem adj_pos (h : i < C.n) : 0 < C.adjust i := by linarith [C.adjust_bounds h]

theorem cut_gap (h : i < C.n) (hlo : C.lo (i+1) ≤ u) (hhi : u ≤ C.last) :
    2/5 * pitch i < C.rail (i+1) u - C.cut i u ∧
      C.rail (i+1) u - C.cut i u < pitch i := by
  rw [C.cut_rail]
  have a := C.narrow h.le
  have b := C.width
  have m := C.mid_lt_lo h.le
  have pos : 0 < u-mid i := by linarith
  have w : 0 < pitch i-C.w := by linarith
  have t := C.last_tail i
  unfold lo at hlo
  rw [center_step] at hlo t
  unfold mid at *
  constructor
  · linarith only [a,b,hlo,mul_lt_mul_of_pos_right (C.regular i h).1 w,
      mul_lt_mul_of_pos_right (C.adjust_bounds h).1 pos]
  · linarith only [a,b,t,hhi,mul_lt_mul_of_pos_right (C.regular i h).2 w,
      mul_lt_mul_of_pos_right (C.adjust_bounds h).2 pos]

theorem last_gap (h : i < C.n) :
    2/5 * pitch i < C.rail (i+1) C.last - C.cut i C.last ∧
      C.rail (i+1) C.last - C.cut i C.last < pitch i :=
  C.cut_gap h ((C.lo_lt_hi _).le.trans (C.last_hi h)) (le_refl _)

theorem next_last (h : i+1 < C.n) : C.cut i C.last < C.cut (i+1) C.last := by
  have m : 0 < mid (i+1)-C.last+pitch i/10 := by
    unfold mid
    linarith [C.last_tail i,pitch_pos (i+1)]
  have s := C.step_pos h
  have low : -(11/100)*pitch i < C.rail (i+1+1) C.last - C.rail (i+1) C.last := by
    rw [C.rail_step]
    linarith only [mul_pos s m,mul_lt_mul_of_pos_right (C.regular _ h).2 (pitch_pos i),
      pitch_pos i]
  have a := (C.last_gap (by omega : i < C.n)).1
  have b := (C.last_gap h).2
  rw [pitch_step] at b
  linarith only [low,a,b,pitch_pos i]

theorem cut_next (h : i+1 < C.n) (hu : u ≤ C.last) : C.cut i u < C.cut (i+1) u := by
  have rise : 0 < step C.I (i+1) + C.adjust (i+1) - C.adjust i := by
    linarith [C.regular _ h,C.adjust_bounds h,C.adjust_bounds (by omega : i < C.n)]
  have ch := C.next_last h
  unfold cut at ch ⊢
  rw [show slope C.I (i+1+1) = slope C.I (i+1) + step C.I (i+1) by rfl] at ch ⊢
  linarith only [ch,mul_nonneg rise.le (sub_nonneg.mpr hu)]

theorem cut_order (h : i < j) (hj : j < C.n) (hu : u ≤ C.last) :
    C.cut i u < C.cut j u :=
  interval_strict (fun k => C.cut k u) h (fun k _ hk => C.cut_next (by omega) hu)

theorem disjoint (h : i < j) (hj : j < C.n) (hu : u ≤ C.last) {x : ℝ}
    (hi : x = C.cut i u) (hj' : x = C.cut j u) : False :=
  (C.cut_order h hj hu).ne (hi.symm.trans hj')

theorem join_sign (h : i < C.n) :
    (C.cut i u ≤ C.join i u ↔ mid i ≤ u) ∧
    (C.cut i u = C.join i u ↔ u = mid i) := by
  have pos : 0 < step C.I i / 2 + C.adjust i := by linarith [C.step_pos h,C.adj_pos h]
  constructor
  · rw [← sub_nonneg,C.join_cut,mul_nonneg_iff_of_pos_left pos,sub_nonneg]
  · rw [eq_comm,← sub_eq_zero,C.join_cut,mul_eq_zero,or_iff_right pos.ne',sub_eq_zero]

theorem before_cut (h : i < C.n) (hu : u ≤ C.hi i) : C.rail i u < C.cut i u := by
  have ht := (C.hi_lt_mid h.le).trans_le (le_refl _)
  have a : C.rail i u ≤ C.join i u :=
    le_add_of_nonneg_right (mul_nonneg (by linarith [C.step_pos h]) (sub_nonneg.mpr hu))
  exact a.trans_lt (lt_of_not_ge (fun ht' => (hu.trans_lt ht).not_ge ((C.join_sign h).1.mp ht')))

theorem after_cut (h : i < C.n) (hu : C.lo (i+1) ≤ u) (ht : u ≤ C.last) :
    C.cut i u < C.rail (i+1) u := by
  linarith only [(C.cut_gap h hu ht).1,pitch_pos i]

theorem last_rail (h : i < C.n) : C.cut i C.last < C.rail C.n C.last := by
  rcases Nat.eq_or_lt_of_le h with e|e
  · rw [← e] at *
    linarith only [(C.last_gap h).1,pitch_pos i]
  · let j := C.n - 1
    have le : i < j := by unfold j; omega
    have lt : j < C.n := by unfold j; omega
    have a := (C.last_gap lt).1
    rw [show j+1 = C.n by unfold j; omega] at a
    linarith only [C.cut_order le lt (le_refl C.last),a,pitch_pos j]

#print axioms cut_order
#print axioms last_rail
end Chain
end FreeNet.Distributed.DividerSpine
