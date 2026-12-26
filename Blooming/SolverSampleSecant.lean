import SolverSampleSlope

noncomputable section
namespace TriangleTree.FanSample
open SaddleKin Crossing
open scoped Classical
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 512

open SaddleMount
variable {r a t u : ℝ} {i j k : ℕ} {p q : Profile}

def middle (r : ℝ) (j k : ℕ) := r^20*(center j + center k)

def residual (j k : ℕ) (p q : Profile) (t u : ℝ) :=
  (center k-center j)*(u+t) + (q.height u - p.height t)

theorem difference :
    height r i k q u - height r i j p t =
      middle r j k * (longitudinal r k u - longitudinal r j t) +
        r^44 * residual j k p q t u := by
  simp only [height,support,middle,longitudinal,residual,Book.Attach.tangent,center]
  ring

theorem residual_bound (l : j < k) (f : Fits p) (g : Fits q)
    (ht : |t| ≤ 5) (hu : |u| ≤ 5) :
    |residual j k p q t u| ≤ 20*(center k - center j) := by
  have z := center_gap l
  have pos : 0 ≤ center k - center j := by linarith only [z]
  have w : |u+t| ≤ 10 := by linarith only [abs_add_le u t,ht,hu]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg pos]
  have h := abs_sub (q.height u) (p.height t)
  linarith only [h,g.value hu,f.value ht,z,mul_le_mul_of_nonneg_left w pos]

theorem near_middle (d : Side) (s : Pair.Small r) (l : j < k) (f : Fits p) (g : Fits q)
    (ht : |t| ≤ 5) (hu : |u| ≤ 5) :
    |secant d (point d r i j a p t) (point d r i k a q u) - middle r j k| ≤ 40*r^44 := by
  have b := separate s l ht hu
  have z : 0 < longitudinal r k u - longitudinal r j t := by
    linarith only [b,center_gap l]
  rw [secant_value,difference,add_div,mul_div_cancel_right₀ _ z.ne',add_sub_cancel_left,
    abs_div,abs_of_pos z,abs_mul,abs_of_pos (pow_pos s.pos 44),div_le_iff₀ z]
  have pos := pow_nonneg s.pos.le 44
  exact (mul_le_mul_of_nonneg_left (residual_bound l f g ht hu) pos).trans (by
    linarith only [mul_le_mul_of_nonneg_left b pos])

#print axioms near_middle

end TriangleTree.FanSample
