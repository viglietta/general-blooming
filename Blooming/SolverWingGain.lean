import SolverWingChart
import SolverWingBalance
import SolverWingExactWidth

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open Scale
namespace Chart
variable (c : Chart) (h : 0 < c.headroom)

theorem fraction :
    (c.window h).fraction = (c.t-c.p.low)/(c.p.high-c.p.low) := by
  have p := c.pos
  simp only [Window.fraction,window,v,lower,upper,FanSample.signed,FanSample.longitudinal]
  rw [show FanSample.center c.j + c.r^24*c.t - (FanSample.center c.j + c.r^24*c.p.low)
        = c.r^24*(c.t-c.p.low) by ring,
      show FanSample.center c.j + c.r^24*c.p.high - (FanSample.center c.j + c.r^24*c.p.low)
        = c.r^24*(c.p.high-c.p.low) by ring]
  exact mul_div_mul_left _ _ (pow_ne_zero 24 p.ne')

theorem terminal_weight (a : c.p.Terminal) (b : c.p.Short) :
    (c.window h).fraction = weight c.t := by
  obtain ⟨u,v⟩ := Profile.full_length a b
  rw [c.fraction h,u,v]
  unfold weight
  ring

theorem terminal_gain (a : c.p.Terminal) (b : c.p.Short) (u e f : ℝ) :
    mean (c.window h).fraction (u*e) (u*f) = gain c.t u e f := by
  rw [c.terminal_weight h a b]
  unfold mean gain
  ring

theorem logical_deficit (a : c.p.height c.t ≤ -1/64) (z : c.Z = c.r^44) :
    (c.window h).excess ≤ -1/64 := by
  change c.r^44*c.p.height c.t / c.Z ≤ _
  rw [z,mul_div_cancel_left₀ _ (pow_ne_zero 44 c.pos.ne')]
  exact a

#print axioms terminal_gain
end Chart
end TriangleTree.Crossing
