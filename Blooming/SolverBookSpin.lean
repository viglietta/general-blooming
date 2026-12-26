import SolverBookRadius

noncomputable section
namespace TriangleTree.Book.Attach
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleMount.AcyclicStress Finset
open scoped Classical
set_option maxHeartbeats 360000
set_option synthInstance.maxSize 512

open SaddleKin (V sub sm)
open SaddleMount SaddleMount.DividerPose
open Pair (abs_prod)
open Backbone
variable {r σ z c : ℝ} {a b p : V}

structure Descent (r σ z : ℝ) (p q : V) : Prop where
  x : |q.x-p.x| ≤ 1000*σ
  y : |q.y-p.y| ≤ 1000*σ
  depth : |q.z-p.z| ≤ 2*σ
  linear : |q.z-p.z+σ*z| ≤ σ*r^37

namespace Opening
variable (h : Opening a b σ z c) (u : Backbone r a b) (v : 0 ≤ σ) (m : σ ≤ 1)
include h u v m

theorem quadratic {t : ℝ} (f : |t| ≤ 16*reach r) :
    |(1-c)*t| ≤ σ*r^38 := by
  have pr := u.pos
  have s : |σ*z/moment a b| ≤ 100*σ*r^40 := h.sine u v
  have e := SupportGuard.quadratic h.circle h.cosine s f
  rw [show 100*σ*r^40*(16*reach r) = 1600*σ by unfold reach; field_simp; ring] at e
  have k := mul_le_mul_of_nonneg_right m (show 0 ≤ 100*σ*r^40 by positivity)
  have g := mul_le_mul_of_nonneg_left (u.drop 40 38) v
  linarith only [e,k,g,mul_nonneg v (pow_pos pr 40).le]

theorem lateral {x y : ℝ} (f : |x| ≤ 8*reach r) (g : |y| ≤ 16*reach r) :
    |SupportGuard.delta (σ*z/moment a b) c x y| ≤ 1000*σ := by
  have pr := u.pos
  have s : |σ*z/moment a b| ≤ 100*σ*r^40 := h.sine u v
  have e := abs_prod s f
  rw [show 100*σ*r^40*(8*reach r)=800*σ by unfold reach; field_simp; ring] at e
  refine (abs_add_le _ _).trans ?_
  have d := mul_le_mul_of_nonneg_left (u.drop 38 0) v
  linarith only [e,h.quadratic u v m g,d,v]

theorem descent (f : Bounded r p) : Descent r σ z p ((spine a b σ z c).move p) := by
  have pr := u.pos
  let H := spine a b σ z c
  obtain ⟨x,y,x',y',z'⟩ := f.arms u σ z c
  have g := abs_prod (h.sine u v) (f.arm u σ z c)
  rw [mul_add,spine_moment u,show 100*σ*r^40*(4/r)=400*σ*r^39 by field_simp; ring] at g
  change |H.sn*(H.first p).z+σ*z| ≤ 400*σ*r^39 at g
  have k : |(H.move p).z-p.z+σ*z| ≤ σ*r^37 := by
    rw [Pivot.z_displacement,SupportGuard.delta,abs_le]
    have d := mul_le_mul_of_nonneg_left (u.drop 38 37) v
    have e := mul_le_mul_of_nonneg_left (u.drop 39 37) v
    have l : |(1-H.cs)*(H.second p).z| ≤ σ*r^38 := h.quadratic u v m z'
    constructor <;> linarith only [abs_le.mp g,abs_le.mp l,d,e,mul_nonneg v (pow_pos pr 37).le]
  have vx : (H.move p).x-p.x = SupportGuard.delta H.sn H.cs (H.first p).x (H.second p).x := by
    simp only [Pivot.move,SaddleKin.add,SaddleKin.transform,sm,sub,SupportGuard.delta,
      Pivot.first,Pivot.second,SaddleKin.cross]
    ring
  have vy : (H.move p).y-p.y = SupportGuard.delta H.sn H.cs (H.first p).y (H.second p).y := by
    simp only [Pivot.move,SaddleKin.add,SaddleKin.transform,sm,sub,SupportGuard.delta,
      Pivot.first,Pivot.second,SaddleKin.cross]
    ring
  change Descent r σ z p (H.move p)
  refine ⟨?_,?_,?_,k⟩
  · rw [vx]; exact h.lateral u v m x x'
  · rw [vy]; exact h.lateral u v m y y'
  rw [abs_le]
  have a := mul_le_mul_of_nonneg_left (u.drop 37 0) v
  constructor <;> linarith only [a,abs_le.mp k,mul_nonneg v h.lower,
    mul_le_of_le_one_right v h.upper,v]

end Opening
#print axioms Opening.descent
end TriangleTree.Book.Attach
