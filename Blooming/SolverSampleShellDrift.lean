import SolverSampleShellWitness

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
set_option maxHeartbeats 400000

variable {ι κ : Type*} {L : ι → Side} {K : κ → Side}
  {μ t τ φ D : ℝ} {P Q : Point} {i j : ι} {k : κ} {I H : Side} {b : Bool}

namespace Joint
variable {a p : ℝ} {X Y Z : Point}

theorem square {x y z w : ℝ} (m : y*z = w*|z|) (h : x*z < 0) :
    y^2 = w^2 ∧ (y-x)^2 = (w+|x|)^2 := by
  rcases lt_or_gt_of_ne (right_ne_zero_of_mul h.ne) with s|s
  · have r : 0 < x := by nlinarith
    rw [abs_of_neg s,mul_neg,← neg_mul] at m
    have g := mul_right_cancel₀ s.ne m
    rw [g,abs_of_pos r]
    constructor <;> ring
  have r : x < 0 := by nlinarith
  rw [abs_of_pos s] at m
  have g := mul_right_cancel₀ s.ne' m
  rw [g,abs_of_neg r]
  constructor <;> ring

structure Trip (H I : Side) (X Y Z : Point) (b : Bool) (D a p t : ℝ) : Prop where
  x : line H X = 0
  y : line H Y = 0
  z : line H Z = -sign b * D * p
  first : X.2.2 = 0
  last : Y.2.2 = 0
  depth : Z.2.2 = p*t
  motion : (along H Z-along H X) * H.det I = sign b * a * p * |H.det I|
  slack : (along H Y-along H X) * H.det I < 0

namespace Trip
variable (u : Trip H I X Y Z b D a p t)

include u in
theorem old_length : alongGap H X Y ^ 2 = sqDist X Y := by
  rw [alongGap,sq_abs,metric H,u.x,u.y,u.first,u.last]
  ring

include u in
theorem distinct : along H Y - along H X ≠ 0 :=
  left_ne_zero_of_mul u.slack.ne

include u in
theorem at_start : sqDist Z X =
    (-sign b * D * p)^2 + (sign b * a * p)^2 + (p*t)^2 := by
  rw [metric H,u.x,u.z,u.depth,u.first,sub_zero,sub_zero,(square u.motion u.slack).1]

include u in
theorem at_end : sqDist Z Y =
    (-sign b * D * p)^2 + (sign b * a * p+alongGap H X Y)^2 + (p*t)^2 := by
  have e := (square u.motion u.slack).2
  rw [sub_sub_sub_cancel_right] at e
  rw [metric H,u.y,u.z,u.depth,u.last,sub_zero,sub_zero,e]
  rfl

end Trip
#print axioms Trip.at_start
#print axioms Trip.at_end
end Joint
end TriangleTree.Book.Jacket
