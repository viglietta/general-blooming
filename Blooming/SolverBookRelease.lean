import SolverBookFixture

noncomputable section
namespace TriangleTree.Book.Clear
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleKin SaddleMount
open FreeNet.Distributed.Twelve.Front (move flat five lift depth axis)
open scoped Classical
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 512

variable {r s t : ℝ} {L R : Rail r} {b : Box} {x y : SaddlePolygon.Point}

namespace Prepared
variable (f : Prepared L R b x y)
include f

theorem moving_left (s : ℝ) :
    let P := model L R b
    let h := depth r (lift .left L x) / D (Front.tilt L) (r^10)
    move .left L s x = (P.leftMove x.1 x.2 (h * U (axis .left L) s)
      (h * B (axis .left L) s)).spatial := by
  intro P h
  have e : leftPlane L.i (Front.tilt L) (r^10) L.A (lift .left L x) := rfl
  unfold move Front.rotate Front.hinge
  rw [f.l.base]
  refine (SaddleKin.left_turn f.l.plate.dpos.ne' e (1/r^3) 0 s).trans ?_
  ext <;> simp only [displaced,add,sm,leftN,Pair.leftMove,Vector.spatial,P,
    model,Pair.mount,Pair.slope,alpha,D,Pair.axisL,Pair.normalL,Vector.cross,cross,
    leftD,h,axis,Side.axis,depth,Front.tilt,lift,DividerPose.leftRef,DividerPose.slope,Pair.x] <;> ring

theorem released_left (a : five r ≤ s) (q : s ≤ flat .left L) :
    Front.Far r (move .left L s x) (move .right R (five r) y) := by
  have p := f.l.pos
  obtain ⟨D,_,hn⟩ := f.properties
  obtain ⟨_,_,qr,qr'⟩ := f.depths
  obtain ⟨ha,amin,hb,bmax⟩ := Front.opening_bounds f.l f.left
    ((show 0 ≤ five r by unfold five; positivity).trans a) q
  rw [f.moving_left s,five,f.right_turn 0]
  intro bad
  exact (D.release_clear f.extents qr qr' hn f.top ha amin hb bmax)
    ⟨bad.1,bad.2.1,bad.2.2⟩

theorem released_right (a : five r ≤ t) (q : t ≤ flat .right R) :
    move .left L (flat .left L) x ≠ move .right R t y := by
  have p := f.h.pos
  have l := (flat_signs (one_pos.trans_le f.h.norm.1) (Front.rate .right R)).1
  have lo := l.trans_le ((show 0 ≤ five r by unfold five; positivity).trans a)
  have e := f.l.coplanar x
  have h := f.l.flat_out f.left
  intro bad
  rw [bad] at e h
  exact lt_asymm h (f.h.root_out f.right lo q e)

end Prepared
#print axioms Prepared.released_left
#print axioms Prepared.released_right
end TriangleTree.Book.Clear
