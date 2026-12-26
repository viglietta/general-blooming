import SolverWingBlend
import SolverWingWindow

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open Scale
namespace Window
variable (w : Window)

def fraction := (w.center-w.lo)/(w.hi-w.lo)

theorem range (left : w.lo ≤ w.center) (right : w.center ≤ w.hi) :
    0 ≤ w.fraction ∧ w.fraction ≤ 1 := by
  have c := sub_pos.mpr w.wide
  exact ⟨div_nonneg (sub_nonneg.mpr left) c.le,
    (div_le_one c).mpr (sub_le_sub_right right _)⟩

variable {r H : ℝ} (v z : ℝ)
theorem change (h : 0 ≤ H)
    (l : |v| + |(w.lo-w.tip)*(w.weights v z).a| ≤ H*r^2*(w.hi-w.lo))
    (u : |v| + |(w.hi-w.tip)*(w.weights v z).a| ≤ H*r^2*(w.hi-w.lo)) :
    Bound r 2 H ((w.weights v z).b - (1-w.fraction)) ∧
      Bound r 2 H (1-(w.weights v z).a-(w.weights v z).b-w.fraction) := by
  have c := sub_pos.mpr w.wide
  have f : w.fraction * (w.hi-w.lo) = w.center-w.lo :=
    div_mul_cancel₀ _ c.ne'
  have e := w.longitudinal v z
  constructor <;> refine ⟨h,(mul_le_mul_iff_left₀ c).mp ?_⟩ <;>
    rw [← abs_of_pos c,← abs_mul,abs_of_pos c]
  · rw [show ((w.weights v z).b-(1-w.fraction))*(w.hi-w.lo) =
        -(v + (w.hi-w.tip)*(w.weights v z).a) by linear_combination f - e,abs_neg]
    exact (abs_add_le _ _).trans u
  · rw [show (1-(w.weights v z).a-(w.weights v z).b-w.fraction)*(w.hi-w.lo) =
        v + (w.lo-w.tip)*(w.weights v z).a by linear_combination e - f]
    exact (abs_add_le _ _).trans l

theorem blend (h : 0 ≤ H) (small : H*r^2 ≤ 1)
    (left : w.lo ≤ w.center) (right : w.center ≤ w.hi)
    (l : |v| + |(w.lo-w.tip)*(w.weights v z).a| ≤ H*r^2*(w.hi-w.lo))
    (u : |v| + |(w.hi-w.tip)*(w.weights v z).a| ≤ H*r^2*(w.hi-w.lo)) :
    Blend r H (w.weights v z).b (1-(w.weights v z).a-(w.weights v z).b) w.fraction := by
  obtain ⟨a,b⟩ := w.change v z h l u
  obtain ⟨f,g⟩ := w.range left right
  refine ⟨?_,?_,a,b⟩
  · exact abs_le.mpr (by constructor <;> linarith only [f,g,abs_le.mp (a.size.trans small)])
  · exact abs_le.mpr (by constructor <;> linarith only [f,g,abs_le.mp (b.size.trans small)])

#print axioms blend
end Window
end TriangleTree.Crossing
