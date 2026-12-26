import DividerSpineRim

noncomputable section
namespace FreeNet.Distributed.DividerSpine.Chain

variable (C : Chain) {i j : ℕ}

def speed (i : ℕ) := C.rise + slope C.I (i+1) + C.adjust i

theorem rise_upper : C.rise < 9*C.T := by
  have h : C.rise /10 < C.rise * (C.last - 9/10) := by
    linarith only [mul_lt_mul_of_pos_left C.last_bounds.1 C.rise_pos]
  linarith only [h,C.rise_mul,C.finish_box.2,C.T_pos]

theorem speed_bounds (hi : i < C.n) : 7*C.T < C.speed i ∧ C.speed i < 10*C.T := by
  have h : (i+1:ℝ) ≤ C.n := by exact_mod_cast (show i+1 ≤ C.n from hi)
  have q := C.slope_bound hi
  rw [Nat.cast_succ] at q
  unfold speed
  constructor <;> linarith only [q,h,C.adj_pos hi,C.adjust_bounds hi,C.rise_upper,
    C.rise_bound,C.big,C.T_pos,Nat.cast_nonneg (α:=ℝ) C.n]

theorem rim_difference (hi : i < C.n) (u : ℝ) :
    C.rim u - C.cut i u = C.speed i * (u-C.exit i) := by
  have h := C.exit_eq hi
  unfold speed rim cut at *
  linarith only [h]

theorem exit_late (hi : i < C.n) : C.last - C.w < C.exit i := by
  have h := C.rim_difference hi C.last
  rw [C.rim_last] at h
  have g : C.finish - C.cut i C.last < pitch i := by
    linarith only [(C.last_gap hi).2,C.last_on.1 _ hi]
  have t := mul_lt_mul_of_pos_right (C.speed_bounds hi).1 C.width
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ C.speed i by linarith [C.speed_bounds hi,C.T_pos])
  linarith only [h,g,t,C.T_mul,pitch_bound i]

theorem cut_next_gap (h : i+1 < C.n) :
    pitch i / 5 < C.cut (i+1) C.last - C.cut i C.last := by
  have m : 0 < mid (i+1)-C.last+pitch i/10 := by
    unfold mid
    linarith [C.last_tail i,pitch_pos (i+1)]
  have low : -(11/100)*pitch i < C.rail (i+1+1) C.last - C.rail (i+1) C.last := by
    rw [C.rail_step]
    linarith only [mul_pos (C.step_pos h) m,
      mul_lt_mul_of_pos_right (C.regular _ h).2 (pitch_pos i),pitch_pos i]
  have a := (C.last_gap (by omega : i < C.n)).1
  have b := (C.last_gap h).2
  rw [pitch_step] at b
  linarith only [low,a,b,pitch_pos i]

theorem cut_separation (h : i < j) (hj : j < C.n) {u : ℝ} (hu : u ≤ C.last) :
    pitch i / 5 < C.cut j u - C.cut i u := by
  have h1 : i+1 < C.n := by omega
  have rise : 0 < step C.I (i+1) + C.adjust (i+1) - C.adjust i := by
    linarith [C.regular _ h1,C.adjust_bounds h1,C.adjust_bounds (by omega : i < C.n)]
  have e : C.cut (i+1) u ≤ C.cut j u := by
    rcases Nat.eq_or_lt_of_le h with rfl|l
    · exact le_rfl
    exact (C.cut_order l hj hu).le
  apply lt_of_lt_of_le _ (sub_le_sub_right e (C.cut i u))
  have x := C.cut_next_gap h1
  unfold cut at x ⊢
  rw [show slope C.I (i+1+1) = slope C.I (i+1) + step C.I (i+1) by rfl] at x ⊢
  linarith only [x,mul_nonneg rise.le (sub_nonneg.mpr hu)]

theorem terminal_gap (hi : i < C.n) :
    pitch i / 5 < C.finish - C.cut i C.last := by
  rcases Nat.eq_or_lt_of_le hi with h|h
  · have a := (C.last_gap hi).1
    change i+1 = C.n at h
    rw [h] at a
    unfold finish
    linarith only [a,pitch_pos i]
  change i+1 < C.n at h
  unfold finish
  linarith only [C.cut_next_gap h,C.last_rail h]

theorem trace_space (hi : i < C.n) (y : ℝ)
    (gap : pitch i / 5 < C.speed j * y) (hj : j < C.n) :
    2*C.w^2 < y := by
  have p := (C.speed_bounds hj).1
  have m := mul_lt_mul_of_pos_right (C.speed_bounds hj).2 (sq_pos_of_pos C.width)
  have z : C.T*C.w^2 = C.w := by rw [sq,← mul_assoc,C.T_mul,one_mul]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ C.speed j by linarith [C.T_pos])
  linarith only [gap,m,z,C.narrow hi.le]

theorem exit_room (hi : i < C.n) : mid i + 2*C.w^2 < C.exit i ∧ C.exit i + 2*C.w^2 < C.last := by
  constructor
  · have large := (C.last_hi hi)
    unfold Chain.hi at large
    rw [center_step] at large
    have h := mul_lt_mul_of_pos_right C.short C.width
    have t := C.narrow hi.le
    have e := C.exit_late hi
    unfold mid
    linarith only [large,h,t,e,C.width]
  · have h := C.rim_difference hi C.last
    rw [C.rim_last] at h
    have g := C.trace_space hi _ ((C.terminal_gap hi).trans_eq h) hi
    linarith only [g]

theorem exit_room_order (h : i < j) (hj : j < C.n) :
    C.exit i + C.w^2 < C.exit j - C.w^2 := by
  have hi := h.trans hj
  have gap := C.cut_separation h hj (C.exit_range hi).2.le
  have e := C.rim_difference hj (C.exit i)
  rw [C.exit_eq hi] at e
  have p : pitch i / 5 < C.speed j * (C.exit j-C.exit i) := by linarith only [gap,e]
  linarith only [C.trace_space hi _ p hj]

theorem bracket_gap (hi : i < C.n) {δ : ℝ} (pos : 0 < δ) :
    let x := C.exit i-C.w*δ
    let y := C.exit i+C.w*δ
    C.rim x-C.cut i x < -7*δ ∧ 7*δ < C.rim y-C.cut i y := by
  intro x y
  have z : C.T*(C.w*δ) = δ := by rw [← mul_assoc,C.T_mul,one_mul]
  have t := mul_lt_mul_of_pos_right (C.speed_bounds hi).1 (mul_pos C.width pos)
  rw [C.rim_difference hi,C.rim_difference hi]
  unfold x y
  constructor <;> linarith only [z,t]

theorem bracket_room (hi : i < C.n) {δ : ℝ} (pos : 0 < δ) (small : δ ≤ C.w) :
    mid i < C.exit i-C.w*δ ∧ C.exit i+C.w*δ < C.last := by
  constructor <;> linarith only [C.exit_room hi,mul_le_mul_of_nonneg_left small C.width.le,
    mul_pos C.width pos]

#print axioms exit_room
#print axioms exit_room_order
#print axioms bracket_gap
end FreeNet.Distributed.DividerSpine.Chain
end
