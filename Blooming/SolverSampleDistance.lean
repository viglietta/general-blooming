import SolverSampleSight

noncomputable section
namespace TriangleTree.FanSample
open SaddleKin Crossing
open scoped Classical
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 512

open SaddleMount
open Pair (abs_prod)
open Book.Attach (travel reach tangent)
variable {r u I a b : ℝ} {d : Side}

theorem travel_scaled (s : Pair.Small r) (u : ℝ) :
    r^40 * travel r u = -u := by
  have p := s.pos
  unfold travel reach
  field_simp

theorem line_scaled (e : Rail r I a) (hu : |u| ≤ 2) :
    |r^40 * line I a (travel r u)| ≤ 6*r^39 := by
  have q := abs_prod (abs_of_pos (pow_pos e.pos 40)).le e.offset
  rw [show r^40*(2/r) = 2*r^39 by have := e.pos; field_simp] at q
  rw [line,mul_add,mul_left_comm (r^40) a,travel_scaled e.toSmall]
  apply (abs_add_le _ _).trans
  have b := abs_prod e.rate (show |-u| ≤ 2 by rwa [abs_neg])
  linarith only [q,b]

theorem roof_scaled (e : Rail r I a) (d : Side) (hu : |u| ≤ 2) :
    |r^40 * roof d r I a (travel r u)| ≤ 3*r^10 := by
  have p := e.pos
  have f : |r^40 * d.base (1/r^3)| ≤ r^37 := by
    rw [abs_mul,abs_of_pos (pow_pos p 40),show |d.base (1/r^3)| = 1/r^3 by
      cases d <;> simp [Side.base,abs_of_pos p]]
    apply le_of_eq
    field_simp
  have k := (abs_add_le _ _).trans (add_le_add (line_scaled e hu) hu)
  have l := abs_prod (abs_of_pos (pow_pos p 10)).le k
  rw [roof,mul_add,mul_left_comm (r^40) (r^10),mul_sub,travel_scaled e.toSmall,sub_neg_eq_add]
  apply (abs_add_le _ _).trans
  linarith only [f,l,e.drop 37 10,e.drop 49 10,pow_pos p 10]

theorem tilt_limits (e : Rail r I a) (h : |b| ≤ 2*r^19) :
    |alpha b (r^10) a| ≤ r^10 ∧ |b| ≤ 1 := by
  have t := abs_prod h (abs_of_pos (pow_pos e.pos 10)).le
  have d : |D b (r^10)| ≤ 2 := by
    unfold D
    apply (abs_sub _ _).trans
    rw [abs_one]
    linarith only [t,e.drop 29 0]
  constructor
  · unfold alpha
    apply (abs_add_le _ _).trans
    linarith only [abs_prod d e.rate,t,e.drop 39 10,e.drop 29 10,pow_pos e.pos 10]
  linarith only [h,e.drop 19 0]

#print axioms roof_scaled
#print axioms tilt_limits

end TriangleTree.FanSample
