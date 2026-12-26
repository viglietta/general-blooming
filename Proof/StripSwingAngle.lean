import StripSwingReflect
noncomputable section
namespace PairedInteger.Strip.Topology.Swing
open SaddleShell SaddleShell.DividerMotion
open SaddleMount.EffectivePlane (Plane lift residual)
open SaddleMount.ExplicitNormal (dot)
open Real
open scoped Classical
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
local notation "ip" => SaddleMount.EffectivePlane.inner
variable {F : Point ≃ₜ Point} {v w n m P Q : Point}

def sloped (θ : ℝ) : Point := (-sin θ,cos θ,0)
def down : Point := (0,-1,0)

theorem first (θ : ℝ) (P X : Point) :
    mirror P (sloped θ) X =
      let d := -sin θ*(X.1-P.1) + cos θ*(X.2.1-P.2.1)
      (X.1+2*sin θ*d, X.2.1-2*cos θ*d, X.2.2) := by
  have l : ip (sloped θ) (sloped θ) = 1 := by
    simp [SaddleMount.EffectivePlane.inner,sloped,←pow_two,sin_sq_add_cos_sq]
  rw [mirror,l]
  ext <;> simp [push,SaddleMount.EffectivePlane.inner,sloped] <;> ring

theorem second (θ : ℝ) (h : cos θ < 1) (P X : Point) :
    mirror P (sloped θ + down) X =
      (P.1 - cos θ*(X.1-P.1) - sin θ*(X.2.1-P.2.1),
       P.2.1 - sin θ*(X.1-P.1) + cos θ*(X.2.1-P.2.1),X.2.2) := by
  have l : ip (sloped θ+down) (sloped θ+down) = 2*(1-cos θ) := by
    simp [SaddleMount.EffectivePlane.inner,sloped,down]
    linear_combination sin_sq_add_cos_sq θ
  have e : 0 < 1-cos θ := sub_pos.mpr h
  rw [mirror,l]
  ext <;> simp [push,SaddleMount.EffectivePlane.inner,sloped,down]
  · field_simp
    linear_combination -(X.1-P.1)*sin_sq_add_cos_sq θ
  · field_simp
    ring

theorem opened {θ : ℝ} (h : Initial θ) (P X : Point) :
    swing P (sloped θ) down X = turn P.1 P.2.1 (π-θ) X := by
  have c : cos θ < 1 := by nlinarith only [sin_sq_add_cos_sq θ,sq_pos_of_pos h.sine]
  rw [swing,second θ c,first]
  ext <;> simp only [turn,sin_pi_sub,cos_pi_sub]
  · ring
  · linear_combination 2*(sin θ*(X.1-P.1)-cos θ*(X.2.1-P.2.1))*sin_sq_add_cos_sq θ

#print axioms opened
end PairedInteger.Strip.Topology.Swing
end
