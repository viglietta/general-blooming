import SolverSampleRegion

noncomputable section
namespace TriangleTree.FanSample
open SaddleKin Crossing
open scoped Classical
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 512

open SaddleMount
open Book.Attach (reach)

def hinge (d : Side) (r I a v : ℝ) := d.hinge (1/r^3) (r^10) I a v
def roof (d : Side) (r I a v : ℝ) := d.base (1/r^3) + r^10*(line I a v-v)

variable {d : Side} {r I a v : ℝ} {p : V}

theorem hinge_Y : d.Y (hinge d r I a v) = v := by cases d <;> rfl
theorem hinge_Z : d.base (hinge d r I a v).z = roof d r I a v := by
  cases d
  · rfl
  · simp only [hinge,Side.hinge,Side.base,rightH,roof]
    ring

structure Rail (r I a : ℝ) : Prop extends Pair.Small r where
  offset : |I| ≤ 2/r
  rate : |a| ≤ 2*r^39

namespace Rail
variable (h : Rail r I a)
include h

theorem depth : 1 ≤ 1/r^3 := by
  rw [le_div_iff₀ (pow_pos h.pos 3)]
  linarith only [h.drop 3 0,pow_pos h.pos 3]

theorem deviation (q : Inside d r p) :
    |r^10 * (line I a (d.Y p) - d.Y p)| ≤ 1/4 := by
  have y : |d.Y p| ≤ 2/r := (abs_of_pos q.ahead).trans_le q.near
  have s : |a| ≤ 1 := by linarith only [h.rate,h.drop 39 0,pow_pos h.pos 39]
  have e := Pair.abs_prod (abs_of_pos (pow_pos h.pos 10)).le
    ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add h.offset (Pair.abs_prod s y))) y))
  apply e.trans
  have w : r^10 * (2/r + 1*(2/r) + 2/r) = 6*r^9 := by
    have hr := h.pos
    field_simp
    ring
  rw [w]
  linarith only [h.drop 9 0,pow_pos h.pos 9]

theorem sign (q : Inside d r p) :
    d.base 1 * (d.base p.z - roof d r I a (d.Y p)) < 0 := by
  have e := abs_le.mp (h.deviation q)
  have u := abs_le.mp q.level
  unfold roof
  cases d <;> simp only [Side.base] at u ⊢ <;> linarith only [e,u,h.depth]

theorem high {v : ℝ} (l : -(11/10)*reach r ≤ v) (u : v ≤ -(9/10)*reach r) :
    1/2 ≤ roof d r I a v := by
  have hr := h.pos
  have z : r^10*reach r/2 ≤ d.base 1 * (GuardChord.attachment r (d.base 1) I a v).2 -
      (GuardChord.chord 0 0 0 0).atX v :=
    GuardChord.attachment_rise h.toSmall (Book.Attach.sign d) h.offset h.rate
      (by rw [abs_zero]; positivity) (by rw [abs_zero]; positivity)
      (by rw [abs_zero]; positivity) (by rw [abs_zero]; positivity) l u
  have w : 1/r^3 ≤ r^10*reach r/20 := GuardChord.height_small h.toSmall
  rw [GuardChord.chord_at] at z
  unfold roof
  cases d <;> simp only [Side.base,GuardChord.attachment] at z ⊢ <;>
    linarith only [h.depth,w,z]

#print axioms sign
#print axioms high
end Rail

end TriangleTree.FanSample
