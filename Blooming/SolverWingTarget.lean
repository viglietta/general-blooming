import SolverWingMoving
import SolverWingTranslate

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open SaddleMount.DividerPose
open SaddleShell (Placement)
open FanSample (center)
open Scale

namespace Chart
variable {c : Chart} {H s B ε σ u l ξ : ℝ} {P : Placement}
    {h : 0 < c.headroom} {m : MotionData c.r H}

structure Test (c : Chart) (_m : MotionData c.r H) (h : 0 < c.headroom)
    (s B σ _u l ε : ℝ) : Prop where
  site : c.Place s B
  tol : Tolerance c.r H c.Z ε
  caps : 32 ≤ H
  width : 2*σ ≤ c.r^44
  level : |c.Z*l| ≤ 30000*c.r^44
  view : Aperture (c.window h) c.r c.Z l

variable (a : Test c m h s B σ u l ε)

theorem distance {r x y : ℝ} (p : 0 < r) (d : |x| ≤ 1) :
    |y+r^26*x-y| ≤ r^26 := by
  rw [add_sub_cancel_left,abs_mul,abs_of_pos (pow_pos p _)]
  exact mul_le_of_le_one_right (pow_pos p _).le d

include a

theorem Test.left
    (q : Support c.r σ (center c.i) (center c.j) u c.Z ε P)
    (z : c.Z*l-m.amount (c.window h)+σ*u = ξ)
    (x : Vec) (d : ∀ k, |x k| ≤ 1) :
    Located c.r c.Z ε (center c.i+c.r^24*s) (c.v+c.r^26*x 0)
      (goal c.r (center c.i) (center c.j) s c.t+ξ+c.Z*x 2)
      ((c.probe h 0 2 l).point x (c.moving m s false P)) := by
  obtain ⟨D,r,k⟩ := c.track m s false h 0 2 a.view x d a.caps P
  rw [k]
  obtain ⟨p,t⟩ := c.amounts m h
  have b := test_depth a.tol a.level (d 2)
  have v := row a.site (d 0) b r p t
  refine translate a.site.1 a.site.2 a.tol v ?_ (distance c.pos (d 0)) ?_ q a.width ?_
  · rw [sub_self,abs_zero]
    exact (pow_pos c.pos 26).le
  · apply abs_le.mpr
    constructor <;> linarith only [p,t,abs_le.mp b,pow_pos c.pos 44]
  linarith only [z]

theorem Test.right
    (q : Support c.r σ (center c.j) (center c.i) u c.Z ε P)
    (z : -c.Z*l+m.amount (c.window h)+σ*u = ξ)
    (x : Vec) (d : ∀ k, |x k| ≤ 1) :
    Located c.r c.Z ε (c.v+c.r^26*x 1) (center c.i+c.r^24*s)
      (goal c.r (center c.j) (center c.i) c.t s+ξ-c.Z*x 3)
      ((c.probe h 1 3 l).point x (c.moving m s true P)) := by
  obtain ⟨D,r,k⟩ := c.track m s true h 1 3 a.view x d a.caps P
  rw [k]
  obtain ⟨p,t⟩ := c.amounts m h
  have b := test_depth a.tol a.level (d 3)
  have v := column a.site (d 1) b r p t
  refine translate a.site.2 a.site.1 a.tol v (distance c.pos (d 1)) ?_ ?_ q a.width ?_
  · rw [sub_self,abs_zero]
    exact (pow_pos c.pos 26).le
  · apply abs_le.mpr
    constructor <;> linarith only [p,t,abs_le.mp b,pow_pos c.pos 44]
  linarith only [z]

#print axioms Test.left
#print axioms Test.right
end Chart
end TriangleTree.Crossing
