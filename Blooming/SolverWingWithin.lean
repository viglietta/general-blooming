import SolverWingMaterial
import DividerPoseLocal

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open SaddleMount.DividerPose
open SaddleMount.Pair (abs_prod)
open Book.Attach (tangent)
namespace Chart

variable (c : Chart) {B s t x z : ℝ}

def Place (c : Chart) (s B : ℝ) :=
  Site c.r (FanSample.center c.i) c.a s ∧ Site c.r (FanSample.center c.j) B c.t

theorem base_eq : c.base =
    level c.r (FanSample.center c.i) (FanSample.center c.j) +
      slope c.r (FanSample.center c.j) * (c.r^24*c.t) := by
  simp only [base,v,FanSample.support,FanSample.longitudinal,add_sub_cancel_left]
  rfl

theorem size (m : c.Place s B) (hx : |x| ≤ 1) (hz : |c.Z*z| ≤ 40000*c.r^44) :
    |c.v+c.r^26*x| ≤ 1/(500*c.r) ∧
    |c.base+c.Z*z| ≤ 10*c.r^18 := by
  have a := m.2
  have b := abs_prod (abs_of_pos (pow_pos c.pos 24)).le a.signal
  have d := abs_prod (abs_of_pos (pow_pos c.pos 26)).le hx
  have u : 6*c.r^24 ≤ 1/(1000*c.r) := by
    have h := c.pos
    rw [le_div_iff₀ (by positivity)]
    linarith only [a.drop 25 0,pow_pos h 25]
  constructor
  · rw [show 1/(500*c.r) = 2*(1/(1000*c.r)) by have := c.pos; field_simp; norm_num]
    unfold v FanSample.longitudinal
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp a.station,abs_le.mp b,abs_le.mp d,u,
      a.drop 26 24,pow_pos c.pos 26]
  rw [c.base_eq]
  have k := abs_prod a.tilt b
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp (m.1.height m.2),abs_le.mp k,abs_le.mp hz,
    a.drop 43 18,a.drop 44 18,pow_pos c.pos 44]

#print axioms size
end Chart
end TriangleTree.Crossing
