import SolverBookBound
import DividerAxis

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

structure Chord (r a t : ℝ) : Prop extends Pair.Small r where
  tilt : |a| ≤ 2*r^39
  cap : |t| ≤ 2/r

namespace Chord
variable (h : Chord r a t)
include h

theorem origin : |t| ≤ 2/r^3 ∧ |1/r^3+r^10*t| ≤ 2/r^3 ∧ |1/r^3-r^10*t| ≤ 2/r^3 := by
  have pr := h.pos
  have z : 1 ≤ 1/r := (le_div_iff₀ pr).mpr (by linarith only [h.tiny])
  have q : 1/r ≤ 1/r^3 := one_div_le_one_div_of_le (by positivity)
    (by simpa using h.mono (i:=3) (j:=1) (by decide))
  have f := abs_prod (abs_of_pos (pow_pos pr 10)).le h.cap
  rw [show r^10*(2/r)=2*r^9 by field_simp] at f
  rw [show (2:ℝ)/r^3 = 2*(1/r^3) by ring]
  refine ⟨by linarith only [h.cap,q,show (2:ℝ)/r = 2*(1/r) by ring],?_,?_⟩ <;>
    rw [abs_le] <;> constructor <;> linarith only [abs_le.mp f,h.drop 9 0,q,z]

theorem accurate (hi : |i| ≤ 1/r) (hj : |j| ≤ 1/r) :
    |Lever.moment r a t i j - (t-i)| ≤ 32*r^19 := by
  have pr := h.pos
  have u := (abs_sub t i).trans (add_le_add h.cap hi)
  have v := Lever.upper h.toSmall (show |a| ≤ 3*r^39 by
    linarith only [h.tilt,pow_pos pr 39])
  have w := abs_prod (abs_le.mpr
    ⟨by linarith only [Lever.lower r a,pow_pos pr 20],v⟩) u
  rw [show 10*r^20*(2/r+1/r)=30*r^19 by field_simp; ring] at w
  have z := abs_prod h.tilt hj
  rw [show 2*r^39*(1/r)=2*r^38 by field_simp] at z
  have hp : 0 < Lever.ratio r a := zero_lt_one.trans_le (Lever.lower _ _)
  have b := mul_le_mul_of_nonneg_left (Lever.lower r a) (pow_pos pr 19).le
  rw [Lever.moment,abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> linarith only [abs_le.mp z,abs_le.mp w,b,h.mono (i:=38) (j:=19) (by decide)]

theorem cap_arm (hi : |i| ≤ 1/r) (hj : |j| ≤ 1/r) :
    |Lever.moment r a t i j| ≤ 8/r-2 := by
  have k : 1 ≤ 1/r := (le_div_iff₀ h.pos).mpr (by linarith only [h.tiny])
  have u := (abs_sub t i).trans (add_le_add h.cap hi)
  have v := h.accurate hi hj
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp u,abs_le.mp v,h.drop 19 0,k,
    show (8:ℝ)/r=8*(1/r) by ring,show (2:ℝ)/r=2*(1/r) by ring]

end Chord
#print axioms Chord.accurate
end TriangleTree.Book.Attach
