import ShellTube

namespace SaddleShell
noncomputable section
open Real

variable {D t θ R η μ : ℝ} {P Q U V : Point}

def turn (D t θ : ℝ) (P : Point) : Point :=
  (D + (P.1-D)*cos θ - (P.2.1-t)*sin θ,
   t + (P.1-D)*sin θ + (P.2.1-t)*cos θ, P.2.2)

theorem continuous_turn (D t : ℝ) (P : Point) :
    Continuous (fun θ => turn D t θ P) := by
  unfold turn
  fun_prop

@[simp] theorem turn_zero (D t : ℝ) (P : Point) : turn D t 0 P = P := by
  simp [turn]

theorem turn_ray (D t θ φ r z : ℝ) :
    turn D t θ ((ray D t φ r).1,(ray D t φ r).2,z) =
      ((ray D t (φ+θ) r).1,(ray D t (φ+θ) r).2,z) := by
  simp only [turn,ray,cos_add,sin_add,Prod.mk.injEq]
  exact ⟨by ring,by ring,trivial⟩

theorem turn_rigid (D t θ : ℝ) (P Q : Point) :
    sqDist (turn D t θ P) (turn D t θ Q) = sqDist P Q := by
  simp only [sqDist,turn]
  linear_combination ((P.1-Q.1)^2+(P.2.1-Q.2.1)^2) * sin_sq_add_cos_sq θ

theorem axes_cost (D t θ : ℝ) (P : Point) :
    sqDist (turn D t θ P) (turn 0 0 θ P) = 2*(1-cos θ)*(D^2+t^2) := by
  simp only [sqDist,turn]
  linear_combination (D^2+t^2) * sin_sq_add_cos_sq θ

theorem sq_triangle (P Q V : Point) :
    sqDist P V ≤ 2*sqDist P Q+2*sqDist Q V := by
  unfold sqDist
  linarith [sq_nonneg (P.1+V.1-2*Q.1),
    sq_nonneg (P.2.1+V.2.1-2*Q.2.1),sq_nonneg (P.2.2+V.2.2-2*Q.2.2)]

theorem sq_symm (P Q : Point) : sqDist P Q = sqDist Q P := by
  unfold sqDist
  ring

theorem rotating_tube (h0 : sqDist P Q ≤ (10*R)^2)
    (hd : D^2+t^2 ≤ 4*R^2) (θ : ℝ) :
    sqDist (turn D t θ P) (turn 0 0 θ Q) ≤ (20*R)^2 := by
  have hh := sq_triangle (turn D t θ P) (turn 0 0 θ P) (turn 0 0 θ Q)
  rw [axes_cost,turn_rigid] at hh
  have ha := mul_nonneg (show 0 ≤ 1+cos θ by linarith [neg_one_le_cos θ])
    (show 0 ≤ D^2+t^2 by positivity)
  linarith [sq_nonneg R]

theorem axis_scale (hμ : μ ∈ Set.Ioo (0:ℝ) (1/100))
    (hD : D ∈ Set.Icc 0 (13/10*(μ^10)^2))
    (ht : t ∈ Set.Icc 0 ((1+μ^4)*(μ^10)^2)) :
    D^2+t^2 ≤ 4*(radius μ)^2 := by
  have hr := radius_pos hμ.1
  have ht' := thickness hμ ht.2
  have h1 := thickness hμ (le_refl ((1+μ^4)*(μ^10)^2))
  have h2 : D ≤ radius μ := by
    linarith [hD.2,show 0 ≤ μ^4*(μ^10)^2 by positivity,show 0 ≤ (μ^10)^2 by positivity]
  nlinarith [hD.1,ht.1]

theorem leaf_tubes (hμ : μ ∈ Set.Ioo (0:ℝ) (1/100)) (hη : 100*μ < η)
    (hsep : η^2 ≤ sqDist P Q)
    (hu : sqDist U P ≤ (20*radius μ)^2)
    (hv : sqDist V Q ≤ (20*radius μ)^2) : U ≠ V := by
  intro h
  subst V
  have ht := sq_triangle P U Q
  rw [sq_symm P U] at ht
  have hr := radius_pos hμ.1
  have hh : 40*radius μ < η := by
    unfold radius
    have hs := (scale_tube hμ hη).1
    rw [mul_div_assoc] at hs
    linarith
  nlinarith [sq_nonneg (η-40*radius μ),mul_pos hr (sub_pos.mpr hh)]

theorem bridge_margin (h : sqDist P Q ≤ R^2) (hr : 0 ≤ R) :
    |(P.1+P.2.1)-(Q.1+Q.2.1)| ≤ 2*R := by
  unfold sqDist at h
  have h1 : |P.1-Q.1| ≤ R := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (P.2.1-Q.2.1),sq_nonneg (P.2.2-Q.2.2)]
  have h2 : |P.2.1-Q.2.1| ≤ R := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (P.1-Q.1),sq_nonneg (P.2.2-Q.2.2)]
  rw [show P.1+P.2.1-(Q.1+Q.2.1) = P.1-Q.1+(P.2.1-Q.2.1) by ring]
  linarith [abs_add_le (P.1-Q.1) (P.2.1-Q.2.1)]

end
end SaddleShell
