import SolverWingPoint

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

namespace Sample
variable (s : Sample)

structure Room (s : Sample) where
  margin : ℝ
  reach : ℝ
  left : 2*margin < s.window.center - s.window.lo
  right : 2*margin < s.window.hi - s.window.center
  lower : |s.window.lo-s.window.tip| ≤ reach
  upper : |s.window.hi-s.window.tip| ≤ reach
  half : |s.horiz| ≤ margin
  budget : reach * (|s.level - s.window.excess| + 1 + |s.window.tilt| * margin) ≤
    margin * s.window.depth

theorem clear (a : s.Room) : s.Clear := by
  intro x hx z hz
  have v : |s.horiz*x| ≤ a.margin := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith only [hx] : |x| ≤ 1)).trans a.half
  have u : 0 ≤ a.reach := (abs_nonneg _).trans a.lower
  let t := s.window.tilt*(s.horiz*x)
  have b : |s.level + z - s.window.excess - t| ≤
      |s.level - s.window.excess| + 1 + |s.window.tilt| * a.margin := by
    rw [show s.level + z - s.window.excess = s.level - s.window.excess + z by ring]
    refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add le_rfl (by linarith only [hz]))) ?_)
    unfold t
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left v (abs_nonneg _)
  have one (k : ℝ) (h : |k| ≤ a.reach) :
      |k*(s.window.weights (s.horiz*x) (s.level+z)).a| ≤ a.margin := by
    simp only [Window.weights,Window.apex,abs_mul,abs_div,abs_of_pos s.window.behind]
    rw [← mul_div_assoc,div_le_iff₀ s.window.behind]
    exact (mul_le_mul h b (abs_nonneg _) u).trans a.budget
  obtain ⟨l,r⟩ := And.intro (one _ a.lower) (one _ a.upper)
  constructor
  · exact (add_le_add v l).trans_lt (by rw [← two_mul]; exact a.left)
  · exact (add_le_add v r).trans_lt (by rw [← two_mul]; exact a.right)

#print axioms clear
end Sample
end TriangleTree.Crossing
