import SolverWingChart
import SolverSampleFits

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open FanSample (Fits)
open Book.Attach (tangent)
namespace Chart
variable (c : Chart)

theorem abs_t (a : Fits c.p) : |c.t| ≤ 5 :=
  abs_le.mpr ⟨by linarith only [c.covers.1,a.low],by linarith only [c.covers.2,a.high]⟩

theorem grade_pos (a : Fits c.p) : 0 < c.grade := by
  have b : 0 < 2*((c.j : ℝ)+1) + c.p.slope := by
    linarith only [(abs_le.mp a.slope).1,Nat.cast_nonneg (α:=ℝ) c.j]
  unfold grade tangent
  rw [show 2*c.r^20*((c.j:ℝ)+1) + c.r^20*c.p.slope =
      c.r^20 * (2*((c.j : ℝ)+1) + c.p.slope) by ring]
  exact mul_pos (pow_pos c.pos _) b

theorem base_upper (a : Fits c.p)
    (j : |(c.j:ℝ)+1| ≤ 1/c.r) (s : SaddleMount.Pair.Small c.r) :
    c.base ≤ c.r^18 + 10*c.r^43 := by
  have h := SaddleMount.GuardChord.tangent_bound s j
  have t := mul_le_mul h (c.abs_t a) (abs_nonneg _) (by have := c.pos; positivity)
  rw [← abs_mul] at t
  have k : c.r^20*FanSample.center c.j^2 ≤ c.r^18 := by
    have l := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) j 2)
      (pow_nonneg c.pos.le 20)
    rw [sq_abs] at l
    exact l.trans_eq (by have := c.pos; field_simp)
  have e := mul_le_mul_of_nonneg_left (abs_le.mp t).2 (pow_nonneg c.pos.le 24)
  change c.r^24*(tangent c.r c.j*c.t) ≤ _ at e
  simp only [base,v,FanSample.support,FanSample.longitudinal]
  linarith only [k,e,mul_nonneg (pow_nonneg c.pos.le 20) (sq_nonneg (FanSample.center c.i))]

theorem headroom_lower (a : Fits c.p)
    (j : |(c.j:ℝ)+1| ≤ 1/c.r) (s : SaddleMount.Pair.Small c.r)
    (neg : c.tip.y ≤ 0) (high : 3/4 ≤ c.r^30*c.tip.z) :
    1/2 ≤ c.r^30*c.headroom := by
  have g := c.grade_pos a
  have u : 0 ≤ c.v := by
    have l := mul_le_mul_of_nonneg_left (abs_le.mp (c.abs_t a)).1 (pow_nonneg c.pos.le 24)
    simp only [v,FanSample.longitudinal,FanSample.center]
    linarith only [l,s.drop 24 0,Nat.cast_nonneg (α:=ℝ) c.j]
  have y : c.line c.tip.y ≤ 1 := by
    have e := mul_le_mul_of_nonneg_left (abs_le.mp (a.value (c.abs_t a))).2
      (pow_nonneg c.pos.le 44)
    unfold line
    linarith only [c.base_upper a j s,e,mul_nonpos_of_nonneg_of_nonpos g.le
      (sub_nonpos.mpr (neg.trans u)),s.drop 18 0,s.drop 43 0,s.drop 44 0]
  unfold headroom
  linarith only [high,mul_le_mul_of_nonneg_left y (pow_nonneg c.pos.le 30),s.drop 30 0]

#print axioms headroom_lower
end Chart
end TriangleTree.Crossing
