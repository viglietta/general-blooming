import SolverWingWithin

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open SaddleMount.DividerPose
open FanSample (center)
namespace Chart

variable (c : Chart)

def localAt (s x z : ℝ) (b : Bool) : SaddleKin.V :=
  if b then rightLocal c.r (center c.i) c.a s (c.v+c.r^26*x) (-(c.base+c.Z*z))
  else leftLocal c.r (center c.i) c.a s (c.v+c.r^26*x) (c.base+c.Z*z)

variable {s B x z : ℝ}

theorem local_left (m : c.Place s B) (hx : |x| ≤ 1) (hz : |c.Z*z| ≤ 40000*c.r^44) :
    let p := c.localAt s x z false
    |p.x-(center c.i+c.r^24*s)| ≤ c.r^28/100 ∧
    |p.y-(c.v+c.r^26*x)| ≤ c.r^28/1000 ∧
    |p.z-(goal c.r (center c.i) (center c.j) s c.t+c.Z*z)| ≤ 40*c.r^51 := by
  obtain ⟨a,b⟩ := c.size m hx hz
  obtain ⟨u,v,h⟩ := m.1.left_est a b
  refine ⟨u,v,?_⟩
  rw [show goal c.r (center c.i) (center c.j) s c.t+c.Z*z =
      c.base+c.Z*z - slope c.r (center c.i)*(c.r^24*s) by rw [c.base_eq]; unfold goal; ring]
  exact h

theorem local_right (m : c.Place s B) (hx : |x| ≤ 1) (hz : |c.Z*z| ≤ 40000*c.r^44) :
    let p := c.localAt s x z true
    |p.y-(center c.i+c.r^24*s)| ≤ c.r^28/100 ∧
    |p.x-(c.v+c.r^26*x)| ≤ c.r^28/1000 ∧
    |p.z-(goal c.r (center c.j) (center c.i) c.t s-c.Z*z)| ≤ 40*c.r^51 := by
  obtain ⟨a,b⟩ := c.size m hx hz
  have d : |-(c.base+c.Z*z)| ≤ 10*c.r^18 := by rwa [abs_neg]
  obtain ⟨u,v,h⟩ := m.1.right_est a d
  refine ⟨u,v,?_⟩
  rw [show goal c.r (center c.j) (center c.i) c.t s-c.Z*z =
      -(c.base+c.Z*z) + slope c.r (center c.i)*(c.r^24*s) by
        rw [c.base_eq]; unfold goal level; ring]
  exact h

#print axioms local_left
#print axioms local_right
end Chart
end TriangleTree.Crossing
