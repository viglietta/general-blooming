import SolverWingRoll

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open SaddleMount.DividerPose Scale
open SaddleKin (V)
open FanSample (center)

structure Readout (r H a b h : ℝ) (v : V) : Prop where
  x : |v.x-a| ≤ accuracy H*r^27
  y : |v.y-b| ≤ accuracy H*r^27
  z : |v.z-h| ≤ accuracy H*r^46

namespace Chart
variable {c : Chart} {s B H x F z : ℝ} {v : V}

theorem row (m : c.Place s B) (hx : |x| ≤ 1) (hz : |c.Z*z| ≤ 40000*c.r^44)
    (a : Ribbon c.r H F v) (p : 0 ≤ F) (q : F ≤ 20000*c.r^44) :
    Readout c.r H (center c.i+c.r^24*s) (c.v+c.r^26*x)
      (goal c.r (center c.i) (center c.j) s c.t+c.Z*z-F) (c.turned s x z v false) := by
  have b := m.1.toSmall
  have d := a.max b p q
  obtain ⟨X,Y,Z⟩ := c.local_left m hx hz
  have g := c.errorL (x:=x) (z:=z) m a p q
  have small : c.r^28/1000 ≤ c.r^28/100 := by linarith only [pow_pos c.pos 28]
  let U := c.turned s x z v false
  have A := drift (z:=U.x) a b X d.x g.x
  have D := drift (z:=U.y) a b (Y.trans small) d.y g.y
  have C := Scale.rise (z:=U.z) a b Z a.height.size g.z
  exact ⟨A,D,C⟩

theorem column (m : c.Place s B) (hx : |x| ≤ 1) (hz : |c.Z*z| ≤ 40000*c.r^44)
    (a : Ribbon c.r H F v) (p : 0 ≤ F) (q : F ≤ 20000*c.r^44) :
    Readout c.r H (c.v+c.r^26*x) (center c.i+c.r^24*s)
      (goal c.r (center c.j) (center c.i) c.t s-c.Z*z+F) (c.turned s x z v true) := by
  have b := m.1.toSmall
  have d := a.max b p q
  obtain ⟨Y,X,Z⟩ := c.local_right m hx hz
  have g := c.errorR (x:=x) (z:=z) m a p q
  have small : c.r^28/1000 ≤ c.r^28/100 := by linarith only [pow_pos c.pos 28]
  let U := c.turned s x z v true
  have A := drift (z:=U.x) a b (X.trans small) d.y g.x
  have D := drift (z:=U.y) a b Y d.x g.y
  have h : |(-v.z)+(-F)| ≤ rest H*c.r^46 := by
    rw [← neg_add,abs_neg]
    exact a.height.size
  have C := Scale.rise (z:=U.z) a b Z h g.z
  rw [sub_neg_eq_add] at C
  exact ⟨A,D,C⟩

#print axioms row
#print axioms column
end Chart
end TriangleTree.Crossing
