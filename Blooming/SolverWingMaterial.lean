import SolverWingChart
import SolverWingApplyWeights

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open SaddleKin
open Book.Attach (tangent)

namespace Chart
variable (c : Chart) (h : 0 < c.headroom) (u z : ℝ)

def material : V :=
  let y := c.v+u
  let q := c.base+c.Z*z
  ⟨FanSample.center c.i + alpha (tangent c.r c.i) (c.r^10) c.a*y + tangent c.r c.i*q,y,q⟩

theorem material_chart :
    Weights.applyV ((c.window h).weights u z) c.tip c.lower c.upper = c.material u z := by
  let w := (c.window h).weights u z
  let pt := Weights.applyV w c.tip c.lower c.upper
  have y : pt.y = c.v+u := (c.window h).longitudinal u z
  have z0 : pt.z = c.base+c.Z*z := by
    have e := Weights.incline w c.tip c.lower c.upper
      (z:=c.base+c.r^44*c.p.height c.t) (t:=c.grade) (v:=c.v) (u:=u)
      (c.on_line c.p.low) (c.on_line c.p.high) y
    change pt.z = c.base+c.r^44*c.p.height c.t+c.grade*u + c.headroom*w.a at e
    have q : c.headroom*w.a+c.r^44*c.p.height c.t+c.grade*u=c.Z*z := c.rise h u z
    linarith only [e,q]
  have x0 : pt.x = FanSample.center c.i + alpha (tangent c.r c.i) (c.r^10) c.a*pt.y +
      tangent c.r c.i*pt.z := Weights.plane w c.tip c.lower c.upper c.incident rfl rfl
  change pt = _
  ext
  · rw [x0,z0,y]; rfl
  · exact y
  · exact z0

theorem material_point (b : Bool) :
    (c.triangle b).atPoint ((c.window h).weights u z) = orient b (c.material u z) :=
  (Weights.action _ _ _ _ _).trans (congrArg (orient b) (c.material_chart h u z))

#print axioms material_point
end Chart
end TriangleTree.Crossing
