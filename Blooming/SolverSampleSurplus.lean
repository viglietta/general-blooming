import SolverSampleGap

noncomputable section
namespace TriangleTree.FanSample
open SaddleKin Crossing
open scoped Classical
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 512

open SaddleMount
variable {r a t u : ℝ} {i j k : ℕ} {p q : Profile}

private theorem quadratic (s : Pair.Small r) {x y : ℝ}
    (a : 1 ≤ |x|) (b : |y| ≤ 5) (c : |t| ≤ 5) :
    x^2/2 ≤ x^2 + 2*x*r^24*t + r^24*y := by
  have q : |x| ≤ x^2 := by
    rw [← sq_abs]
    nlinarith only [a]
  have h : |2*x*t + y| ≤ 15*x^2 := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [b,q,a,mul_le_mul_of_nonneg_left c (abs_nonneg x)]
  have l : r^24 * (-(15*x^2)) ≤ r^24 * (2*x*t+y) :=
    mul_le_mul_of_nonneg_left (abs_le.mp h).1 (pow_nonneg s.pos.le 24)
  linarith only [l,mul_le_mul_of_nonneg_right (tiny s) (sq_nonneg x),sq_nonneg x]

theorem surplus (s : Pair.Small r) (f : Fits p) (b : Bool) (ne : j ≠ k) :
    r^20 * ((center j - center k)^2/2) ≤
      height r i j p (atEnd p b) - support r i k (longitudinal r j (atEnd p b)) := by
  have z : 1 ≤ |center j-center k| := by
    rcases lt_or_gt_of_ne ne with l|l
    · rw [abs_sub_comm]
      exact (center_gap l).trans (le_abs_self _)
    · exact (center_gap l).trans (le_abs_self _)
  have e := f.endpoint b
  refine (mul_le_mul_of_nonneg_left (quadratic s z (f.value e) e)
    (pow_nonneg s.pos.le 20)).trans_eq ?_
  rw [height,add_sub_right_comm,change_of_tangent]
  ring

theorem signed_surplus (d : Side) (s : Pair.Small r) (f : Fits p) (b : Bool) (ne : j ≠ k) :
    r^20 * ((center j - center k)^2/2) ≤
      d.base (point d r i j a p (atEnd p b)).z -
        support r i k (d.Y (point d r i j a p (atEnd p b))) := by
  rw [along]
  cases d
  · exact surplus s f b ne
  · simp only [Side.base,point,expose,signed,neg_neg]
    exact surplus s f b ne

#print axioms signed_surplus

end TriangleTree.FanSample
