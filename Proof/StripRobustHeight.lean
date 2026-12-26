import StripRobustCircle

namespace FreeNet.Layout
noncomputable section
open SaddleKin
variable {E V : Type} (d : Layout E V)

theorem ratio_half {a : State E V} (hi : Interior a) (l : L E) :
    1/2 < ratio (d.dir (.inl l))
      (slope (2*d.r^20*d.row l) (d.r^10) (d.A l)) (d.q * readL a l) := by
  let x := d.q * readL a l
  let k := slope (2*d.r^20*d.row l) (d.r^10) (d.A l)
  let v := d.dir (.inl l)
  have hk : |k| ≤ 1 := (d.plateL l).cBound.trans (by linarith [(d.plateL l).small])
  have h := hi.closed
  have hb := (pair_bounds h.1 h.2.1 h.2.2 l .g).1
  have hx : |x| ≤ 1/10 := by
    unfold x
    rw [abs_mul,abs_of_pos d.qpos]
    nlinarith [d.qpos,d.qsmall]
  have h1 : sq v * x^2 ≤ 3*(1/10)^2 :=
    mul_le_mul (d.axis_bound _) (by nlinarith [abs_le.mp hx]) (sq_nonneg _) (by norm_num)
  have h2 : |k*x| ≤ 1*(1/10) := by rw [abs_mul]; gcongr
  change 1/2 < ratio v k x
  unfold ratio C U SaddleKin.B
  have hp := chart_pos v x
  field_simp
  linarith [(abs_le.mp h2).1]

theorem high_plane {b : Angles E V} (h : d.circle b) (hi : d.inner b) (l : L E) :
    1 < Q (1/d.r^3) (d.r^10) (d.rotL b l 0 0) := by
  let a := d.decodeA b
  have same : d.angles a = b := d.chart_cancel h (fun i => (hi.1 i).le)
  rw [← same]
  have hp : leftPlane (d.row l) (2*d.r^20*d.row l) (d.r^10) (d.A l) (d.ptL l 0 0) := rfl
  have p := height_left (d.plateL l).dpos.ne' hp (1/d.r^3) 0 (d.q*readL a l)
  refine lt_of_lt_of_eq ?_ p.symm
  have hq := d.ratio_half hi.2 l
  have hr := d.small.pos
  have hi' : 0 < d.row l := by linarith [(d.rows l).1]
  simp only [Q, ptL, mul_zero, add_zero, sub_zero]
  have a₀ : 2 < 1/d.r^3 := by
    rw [lt_div_iff₀ (pow_pos hr 3)]
    linarith only [d.small.drop 3 0]
  apply lt_of_eq_of_lt (show (1:ℝ) = 2*(1/2) by ring)
  gcongr
  all_goals first | exact hq | positivity | linarith [mul_pos (pow_pos hr 10) hi']


end
end FreeNet.Layout
