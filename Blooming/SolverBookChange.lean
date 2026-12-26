import SolverBookTravel

noncomputable section
namespace TriangleTree.Book.Attach
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleMount.AcyclicStress Finset
open scoped Classical
set_option maxHeartbeats 360000
set_option synthInstance.maxSize 512

open SaddleMount SaddleMount.DividerPose SaddleKin SupportGuard
open Pair (abs_prod)
variable {r a t s c i j m σ : ℝ}

structure Change (r σ : ℝ) (p q : V) (u : ℝ) : Prop where
  x : |q.x-p.x| ≤ r^39
  y : |q.y-p.y| ≤ r^39
  z : |q.z-p.z| ≤ r^39
  depth : |q.z-p.z| ≤ 16*σ/r^2
  linear : |q.z-p.z-σ*u| ≤ σ*r^12

theorem Total.change {k u : ℝ} {p q : V} (d : Total r σ p q k u) (b : Range r i j σ)
    (m : k ≤ 1/r) : Change r σ p q u := by
  have pr := b.pos
  have pos := b.nonneg
  have h := mul_le_mul_of_nonneg_right m (pow_pos pr 40).le
  rw [show 1/r*r^40=r^39 by field_simp] at h
  refine ⟨d.x.trans h,d.y.trans h,d.z.trans h,d.depth.trans ?_,d.linear.trans ?_⟩
  · apply (mul_le_mul_of_nonneg_right m (show 0 ≤ (8/r)*(2*σ) by positivity)).trans
    exact le_of_eq (by field_simp; ring)
  apply (mul_le_mul_of_nonneg_right m (show 0 ≤ σ*r^13 by positivity)).trans
  exact le_of_eq (by field_simp)

#print axioms Total.change
end TriangleTree.Book.Attach
