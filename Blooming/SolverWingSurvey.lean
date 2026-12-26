import SolverWingMeasurements
import SolverWingTarget

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open SaddleMount.DividerPose
open SaddleShell (Placement)
open FanSample (center)

namespace Chart
variable (c d : Chart) {H : ℝ} (m : MotionData c.r H) (n : MotionData d.r H)
  (h : 0 < c.headroom) (k : 0 < d.headroom)
  (P Q : Placement) (l w ξ : ℝ)

def paired : Pair where
  L := c.probe h 0 2 l
  R := d.probe k 1 3 w
  a := c.moving m d.t false P
  b := d.moving n c.t true Q
  lateral := c.r^26
  vertical := c.Z
  target := goal c.r (center c.i) (center c.j) d.t c.t + ξ
  width := pow_pos c.pos _
  depth := c.zoom

structure Opposite (c d : Chart) : Prop where
  scale : d.r = c.r
  left : d.j = c.i
  right : d.i = c.j
  height : d.Z = c.Z

variable {c d m n h k P Q l w ξ} {ε σ u v : ℝ}

theorem joint (r : Opposite c d)
    (a : c.Test m h d.t d.a σ u l ε) (b : d.Test n k c.t c.a σ v w ε)
    (p : Support c.r σ (center c.i) (center c.j) u c.Z ε P)
    (q : Support d.r σ (center d.j) (center d.i) v d.Z ε Q)
    (s : c.Z*l-m.amount (c.window h)+σ*u = ξ)
    (t : -d.Z*w+n.amount (d.window k)+σ*v = ξ) :
    (paired c d m n h k P Q l w ξ).Precise ε := by
  refine Pair.surveyed (r:=c.r) (Z:=c.Z) (i:=center c.i+c.r^24*d.t) (j:=center c.j+c.r^24*c.t)
    ?_ rfl rfl a.tol.size (a.view.fit 0 2) (b.view.fit 1 3) a.view.grade b.view.grade
  intro x z
  have A := a.left p s x z
  have B := b.right q t x z
  simp only [Chart.v,FanSample.longitudinal,r.scale,r.left,r.right,r.height] at B
  exact ⟨⟨A.x,A.y,A.z⟩,B.x,B.y,B.z⟩

#print axioms joint
end Chart
end TriangleTree.Crossing
