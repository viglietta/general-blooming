import SolverSampleArea
import SolverFanChain

noncomputable section
namespace TriangleTree.FanSample
open SaddleKin Crossing
open scoped Classical
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 512

open Book.Spine (ip wedge)
open SaddleShell (Point)

def normal (d : Side) (a K A : ℝ) : Point :=
  match d with
  | .left => coords (leftN a K A)
  | .right => coords (rightN a K A)

theorem normal_pos (d : Side) (a K A : ℝ) : 0 < Book.Spine.sq (normal d a K A) := by
  cases d <;> simp only [normal,coords,leftN,rightN,Book.Spine.sq,ip] <;>
    linarith only [sq_nonneg (alpha a K A),sq_nonneg a]

variable {d : Side} {i a K A : ℝ} {P Q R : V}
    (p : d.plane i a K A P) (q : d.plane i a K A Q)
include p q

theorem orthogonal : ip (normal d a K A) (coords Q - coords P) = 0 := by
  cases d
  · change leftPlane i a K A P at p
    change leftPlane i a K A Q at q
    unfold leftPlane at p q
    simp [ip,normal,coords,leftN,p,q]
    ring
  · change rightPlane i a K A P at p
    change rightPlane i a K A Q at q
    unfold rightPlane at p q
    simp [ip,normal,coords,rightN,p,q]
    ring

theorem wedge_normal (t : d.plane i a K A R) :
    wedge (coords Q - coords P) (coords R - coords P) =
      area d P Q R • normal d a K A := by
  cases d
  · simp only [Side.plane,leftPlane] at p q t
    ext <;> simp [wedge,normal,coords,leftN,area,Side.Y,Side.base,p,q,t] <;> ring
  · simp only [Side.plane,rightPlane] at p q t
    ext <;> simp [wedge,normal,coords,rightN,area,Side.Y,Side.base,p,q,t] <;> ring

theorem face_proper (t : d.plane i a K A R) (u : 0 < area d P Q R) :
    0 < Book.Spine.size (⟨coords P,coords Q,coords R⟩ : Face) := by
  rw [← Blade.corner_area]
  change 0 < Book.Spine.area (coords R - coords P) (coords Q - coords P)
  have v : area d P R Q = -area d P Q R := by unfold area; ring
  rw [Book.Spine.area,wedge_normal p t q,Book.Spine.sq_smul,v,
    show (-area d P Q R)^2 = area d P Q R ^ 2 by ring]
  exact mul_pos (pow_pos u 2) (normal_pos _ _ _ _)

#print axioms face_proper

end TriangleTree.FanSample
