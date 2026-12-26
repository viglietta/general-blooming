import ShellWitness

namespace FreeNet
noncomputable section
open SaddleShell Real

def extrapolate (r : ℝ) (P : Point) (u z : ℝ) : Point :=
  (u/r*P.1,u/r*P.2.1,z)

theorem fixed_line {P Q : Point} {z w : ℝ} (ne : z ≠ w)
    (h : sqDist P (0,0,z) = sqDist Q (0,0,z))
    (k : sqDist P (0,0,w) = sqDist Q (0,0,w)) :
    P.2.2 = Q.2.2 ∧ P.1^2 + P.2.1^2 = Q.1^2 + Q.2.1^2 := by
  simp only [sqDist,sub_zero] at h k
  have eq : P.2.2 = Q.2.2 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    linarith
  rw [eq] at h
  exact ⟨eq,by linarith⟩

theorem scale_norm {P : Point} {r : ℝ} (hr : 0 < r)
    (h : P.1^2 + P.2.1^2 = r^2) : planeMove (extrapolate r P) := by
  refine ⟨fun z => by simp [extrapolate],?_⟩
  intro u z v w
  simp only [extrapolate,sqDist]
  rw [show (u / r * P.1 - v / r * P.1)^2 + (u / r * P.2.1 - v / r * P.2.1)^2 =
        ((u-v)/r)^2*(P.1^2+P.2.1^2) by ring,h]
  field_simp

theorem radial_ext {r : ℝ} (hr : 0 < r) (β z : ℝ) :
    extrapolate r (radial β r z) = radial β := by
  funext u v
  simp only [radial,extrapolate,Prod.mk.injEq]
  refine ⟨?_,?_,trivial⟩ <;> field_simp

theorem radial_norm (β r z : ℝ) :
    (radial β r z).1^2+(radial β r z).2.1^2 = r^2 := ((radial_plane β).axial r z).2

theorem line_unique {P Q : Point} {r u z w β : ℝ} (hr : 0 < r)
    (h1 : P.2.2 = z) (h2 : Q.2.2 = w)
    (kp : P.1^2+P.2.1^2 = r^2) (kq : Q.1^2+Q.2.1^2 = u^2)
    (d : sqDist P Q = sqDist (radial β r z) (radial β u w)) :
    Q = extrapolate r P u w := by
  rw [(radial_plane β).2] at d
  simp only [sqDist,h1,h2] at d
  have hn : (r*Q.1-u*P.1)^2 + (r*Q.2.1-u*P.2.1)^2 = 0 := by
    linear_combination (u^2-r*u)*kp + (r^2-r*u)*kq + r*u*d
  have hx : r*Q.1 = u*P.1 := sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith))
  have hy : r*Q.2.1 = u*P.2.1 := sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith))
  refine Prod.ext (show Q.1 = u/r*P.1 by field_simp; linarith) (Prod.ext ?_ h2)
  change Q.2.1 = u/r*P.2.1
  field_simp
  linarith

end
end FreeNet
