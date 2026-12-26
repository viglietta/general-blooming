import AcyclicEscape

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

structure Window where
  lo : ℝ
  hi : ℝ
  tip : ℝ
  center : ℝ
  excess : ℝ
  tilt : ℝ
  depth : ℝ
  wide : lo < hi
  behind : 0 < depth

namespace Window
variable (w : Window) (v z : ℝ)

def apex := (z - w.excess - w.tilt*v) / w.depth
def upper := (w.center + v - w.lo + (w.lo-w.tip)*w.apex v z) / (w.hi-w.lo)
def weights : Weights := ⟨w.apex v z,1-w.apex v z-w.upper v z⟩

theorem last : 1-(w.weights v z).a-(w.weights v z).b = w.upper v z := by
  simp only [weights]
  ring

theorem longitudinal :
    (w.weights v z).a*w.tip + (w.weights v z).b*w.lo +
      (1-(w.weights v z).a-(w.weights v z).b)*w.hi = w.center + v := by
  rw [last]
  have e : w.upper v z * (w.hi-w.lo) = w.center + v - w.lo + (w.lo-w.tip)*w.apex v z :=
    div_mul_cancel₀ _ (sub_pos.mpr w.wide).ne'
  simp only [weights]
  linarith only [e]

theorem lifting :
    w.depth*(w.weights v z).a + w.excess + w.tilt*v = z := by
  have h := w.behind.ne'
  simp only [weights,apex]
  field_simp
  ring

theorem middle (l : |v| + |(w.lo-w.tip)*(w.weights v z).a| < w.center - w.lo)
    (r : |v| + |(w.hi-w.tip)*(w.weights v z).a| < w.hi - w.center) :
    (w.weights v z).middle := by
  have e := w.longitudinal v z
  have p := sub_pos.mpr w.wide
  have a : 0 < (1 - (w.weights v z).a - (w.weights v z).b)*(w.hi-w.lo) := by
    have u := abs_le.mp (le_refl |(w.lo-w.tip)*(w.weights v z).a|)
    have t := (abs_le.mp (le_refl |v|)).1
    linarith only [t,l,u.1,e]
  have b : 0 < (w.weights v z).b*(w.hi-w.lo) := by
    have u := le_abs_self ((w.hi-w.tip)*(w.weights v z).a)
    linarith only [r,e,u,le_abs_self v]
  exact ⟨pos_of_mul_pos_left b p.le,by linarith only [pos_of_mul_pos_left a p.le]⟩

#print axioms middle
end Window
end TriangleTree.Crossing
