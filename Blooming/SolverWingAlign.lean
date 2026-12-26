import SolverWingValues

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

namespace Pair

structure Alignment (p : Pair) (x : Vec) (i j e : ℝ) : Prop where
  xL : |(p.L.point x p.a).1-i| ≤ p.lateral*e/2
  yR : |(p.R.point x p.b).2.1-j| ≤ p.lateral*e/2
  yL : |(p.L.point x p.a).2.1-(j+p.lateral*x 0)| ≤ p.lateral*e/2
  xR : |(p.R.point x p.b).1-(i+p.lateral*x 1)| ≤ p.lateral*e/2
  zL : |(p.L.point x p.a).2.2-(p.target+p.vertical*x 2)| ≤ p.vertical*e
  zR : |(p.R.point x p.b).2.2-(p.target-p.vertical*x 3)| ≤ p.vertical*e

variable {p : Pair} {x : Vec} {i j e : ℝ}

private theorem horiz {u v a s h : ℝ} (a₁ : |u-(a+s)| ≤ h/2) (a₂ : |v-a| ≤ h/2) :
    |u-v-s| ≤ h := by
  rw [show u-v-s = u-(a+s)-(v-a) by ring]
  exact (abs_sub _ _).trans ((add_le_add a₁ a₂).trans_eq (by ring))

theorem Alignment.measure (a : p.Alignment x i j e) : p.Sampled e x := by
  refine ⟨horiz a.yL a.yR,horiz a.xR a.xL,?_,?_⟩
  · rw [sub_sub]
    exact a.zL
  · rw [show p.target-(p.R.point x p.b).2.2-p.vertical*x 3 =
      -((p.R.point x p.b).2.2-(p.target-p.vertical*x 3)) by ring,abs_neg]
    exact a.zR

#print axioms Alignment.measure
end Pair
end TriangleTree.Crossing
