import SolverSampleView
import SolverSampleDistance
import SolverSampleClimb

noncomputable section
namespace TriangleTree.FanSample
open SaddleKin Crossing
open scoped Classical
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 512

open SaddleMount
open Book.Attach (travel)
open Pair (abs_prod)
variable {d : Side} {I r u a : ℝ} {n : ℕ} {P Q : V}

structure Spot (d : Side) (r : ℝ) (n : ℕ) (P : V) : Prop extends Inside d r P where
  cap : d.Y P ≤ (n:ℝ)+1
  small : |d.base P.z| ≤ 3*r^18

theorem Spot.scaled (s : Pair.Small r) (h : Spot d r n P) :
    0 ≤ r^40 * d.Y P ∧ r^40 * d.Y P ≤ 2*r^20 := by
  have u := mul_le_mul_of_nonneg_left h.near (pow_pos s.pos 40).le
  rw [show r^40*(2/r) = 2*r^39 by have := s.pos; field_simp] at u
  exact ⟨mul_nonneg (pow_pos s.pos _).le h.ahead.le,
    u.trans (mul_le_mul_of_nonneg_left (s.mono (by decide : 20 ≤ 39)) (by norm_num))⟩

theorem Spot.sight (e : Rail r I a) (g : 1 ≤ u ∧ u ≤ 1001/1000) (h : Spot d r n P) :
    Sight r u (view d (hinge d r I a (travel r u)) P) := by
  have b := h.scaled e.toSmall
  have c := roof_scaled e d (abs_le.mpr (by constructor <;> linarith only [g]) : |u| ≤ 2)
  constructor
  · simp only [view,hinge_Y,mul_sub,travel_scaled e.toSmall]
    linarith only [b,g]
  · simp only [view,hinge_Y,mul_sub,travel_scaled e.toSmall]
    linarith only [b,g,e.drop 20 0]
  · simp only [view,hinge_Y,mul_sub,travel_scaled e.toSmall,abs_le]
    constructor <;> linarith only [b,e.drop 20 0,pow_pos e.pos 20]
  simp only [view,hinge_Z,mul_sub]
  apply (abs_sub _ _).trans
  linarith only [abs_prod (abs_of_pos (pow_pos e.pos 40)).le h.level,c,e.drop 40 10,pow_pos e.pos 10]

theorem Spot.diff {A : V} (s : Pair.Small r) (p : Spot d r n P) (q : Spot d r n Q)
    (x : Sight r u (view d A P)) (y : Sight r u (view d A Q)) :
    |(view d A Q).z/(view d A Q).y - (view d A P).z/(view d A P).y| ≤ allowance n*r^50 := by
  apply x.diff (n:=n) s y
  · simp only [view,sub_sub_sub_cancel_right,abs_le]
    constructor <;> linarith only [p.ahead,q.ahead,p.cap,q.cap]
  simp only [view,sub_sub_sub_cancel_right]
  exact (abs_sub _ _).trans (by linarith only [p.small,q.small])

#print axioms Spot.diff
#print axioms Spot.sight

end TriangleTree.FanSample
