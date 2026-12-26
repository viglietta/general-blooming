import SolverSampleShellPolygon

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
set_option maxHeartbeats 400000

variable {ι κ : Type*} {L : ι → Side} {K : κ → Side}
  {μ t τ φ D : ℝ} {P Q : Point} {i j : ι} {k : κ} {I H : Side} {b : Bool}

namespace Polygon
variable {n : ℕ} (A : Polygon n) (i j : Fin (n+1))

theorem at_start (s : ℝ) :
    (A.normal i s).slack (A.p i).1 (A.p i).2 0 = 0 := by
  simp only [normal,Side.slack,zero_mul]
  ring

theorem at_end (s : ℝ) :
    (A.normal i s).slack (A.p (i+1)).1 (A.p (i+1)).2 0 = 0 := by
  apply mul_right_cancel₀ (A.positive i).ne'
  rw [zero_mul,A.slack]
  unfold turn2
  ring

theorem strict_slack (s : ℝ) (h : j ≠ i) (e : j ≠ i+1) :
    0 < (A.normal i s).slack (A.p j).1 (A.p j).2 0 := by
  apply pos_of_mul_pos_left _ (A.positive i).le
  rw [A.slack]
  exact A.strict i j h e

theorem scaled_det (s t : ℝ) :
    (A.normal i s).det (A.normal j t) * (A.len i * A.len j) =
      A.x i * A.y j - A.y i * A.x j := by
  have h := (A.positive i).ne'
  have e := (A.positive j).ne'
  simp only [Side.det,normal,sub_mul,div_mul_div_comm,div_mul_cancel₀ _ (mul_ne_zero h e)]
  have z := sign_sq A.clockwise
  linear_combination (A.x i * A.y j - A.y i * A.x j) * z

theorem turn_pos (s t : ℝ) :
    0 < sign A.clockwise * (A.normal (i-1) s).det (A.normal i t) := by
  apply pos_of_mul_pos_left _ (mul_pos (A.positive (i-1)) (A.positive i)).le
  rw [mul_assoc,A.scaled_det]
  exact A.bend _

theorem angle_pos (s t : ℝ) :
    0 < |(A.normal (i-1) s).det (A.normal i t)| :=
  abs_pos.mpr (right_ne_zero_of_mul (A.turn_pos i s t).ne')

include A in
theorem prior (i : Fin (n+1)) : i-1 ≠ i :=
  fun z => A.next i ((sub_add_cancel i 1).symm.trans (congrArg (·+1) z))

theorem turn_out (s t : ℝ) :
    0 < sign A.clockwise * (A.normal i s).det (A.normal (i+1) t) := by
  simpa only [add_sub_cancel_right] using A.turn_pos (i+1) s t

#print axioms angle_pos
#print axioms strict_slack
end Polygon
end TriangleTree.Book.Jacket
