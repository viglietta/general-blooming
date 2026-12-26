import SolverSampleLayoutAffine
import SolverBookSpan

noncomputable section
namespace TriangleTree.Book.Clear.Order
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleKin (V Side coords)
open SaddleMount Crossing FanSample Deck Attach Balance.Zigzag
open scoped Classical
set_option maxHeartbeats 440000
set_option synthInstance.maxSize 512

namespace Layout
variable {n : ℕ} {d : Side}

open Comparisons Comparisons.Wing
open FanSample.Clip (Interval)
variable {I : SingleCut.Instance n} {r δ : ℝ}
    {S : Space r (Fintype.card (A I))} {T : Space r (Fintype.card (B I))}
    {w : |δ| ≤ 3} {s : Interval} {l : A I → Interval} {t : B I → Interval} {u : ℕ → Pt}

namespace Axis
open SaddleKin (dot sub Q)
variable {a c p : V} {i : ℕ}

def depth (a c p : V) := dot (sub a c) (sub a p)
def xcoef (r : ℝ) (a c : V) := (a.x-c.x) + r^10*(a.z-c.z)
def ycoef (r : ℝ) (a c : V) := (c.y-a.y) + r^10*(a.z-c.z)

theorem depth_eq (u : Q (1/r^3) (r^10) a = 0) (v : Q (1/r^3) (r^10) p = 0) :
    depth a c p = xcoef r a c * (a.x-p.x) + ycoef r a c * (p.y-a.y) := by
  simp only [depth,xcoef,ycoef,dot,sub]
  have a' := (sub_eq_zero.mp u).symm
  have p' := (sub_eq_zero.mp v).symm
  change a.z = 1/r^3 + r^10*(a.x-a.y) at a'
  change p.z = 1/r^3 + r^10*(p.x-p.y) at p'
  rw [a',p']
  ring

theorem at_foot (a c : V) : depth a c a = 0 := by simp [depth,dot,sub]

theorem blend (a c p q : V) (t : ℝ) :
    depth a c (trim p q t) = (1-t)*depth a c p + t*depth a c q := by
  simp only [depth,dot,sub,trim,SaddleKin.point,SaddleShell.mix3,coords]; ring

variable (b : Backbone r a c)
include b

theorem coefficients :
    reach r /2 ≤ xcoef r a c ∧ xcoef r a c ≤ 2*reach r ∧
    reach r /2 ≤ ycoef r a c ∧ ycoef r a c ≤ 2*reach r := by
  have h := reach_pos b.pos
  have u := mul_le_mul_of_nonneg_left (abs_le.mp b.az).1 (pow_pos b.pos 10).le
  have v := mul_le_mul_of_nonneg_left (abs_le.mp b.az).2 (pow_pos b.pos 10).le
  have s := mul_le_mul_of_nonneg_left (abs_le.mp b.bz).1 (pow_pos b.pos 10).le
  have t := mul_le_mul_of_nonneg_left (abs_le.mp b.bz).2 (pow_pos b.pos 10).le
  have w := mul_le_mul_of_nonneg_right (b.drop 10 0) h.le
  unfold xcoef ycoef
  refine ⟨?_,?_,?_,?_⟩ <;>
    linarith only [h,u,v,s,t,w,abs_le.mp b.ax,b.ay,b.bx,abs_le.mp b.bySide]

theorem width : 0 < depth a c c ∧ depth a c c ≤ 64*reach r^2 := by
  have w : a.x-c.x > 0 := by
    linarith only [abs_le.mp b.ax,b.bx,reach_pos b.pos]
  have v := b.short
  have q : Backbone.span a c ^ 2 = SaddleKin.sq (sub c a) :=
    Real.sq_sqrt (SaddleKin.sq_nn _)
  have t := pow_le_pow_left₀ b.positive.le v 2
  rw [q] at t
  simp only [depth,SaddleKin.sq,dot,sub] at t ⊢
  constructor
  · linarith only [mul_pos w w,sq_nonneg (a.y-c.y),sq_nonneg (a.z-c.z)]
  linarith only [t]

set_option maxRecDepth 4096 in
theorem spare : 0 < r^200 * depth a c c ∧ 4 * (r^200*depth a c c) < r^143 * (reach r/4) := by
  have p := b.pos
  refine ⟨mul_pos (pow_pos p 200) (width b).1,?_⟩
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (width b).2 (pow_pos p 200).le) (by norm_num : (0:ℝ) ≤ 4)) ?_
  unfold Attach.reach
  field_simp
  linarith only [b.drop 17 0,pow_pos p 17]

#print axioms coefficients
#print axioms spare
end Axis
end Layout
end TriangleTree.Book.Clear.Order
