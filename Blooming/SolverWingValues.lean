import SolverWingPrecision

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

namespace Pair
variable (p : Pair) {ε : ℝ}

def Sampled (ε : ℝ) (x : Vec) : Prop :=
  let u := p.L.point x p.a
  let v := p.R.point x p.b
  |u.2.1-v.2.1-p.lateral*x 0| ≤ p.lateral*ε ∧
  |v.1-u.1-p.lateral*x 1| ≤ p.lateral*ε ∧
  |u.2.2-p.target-p.vertical*x 2| ≤ p.vertical*ε ∧
  |p.target-v.2.2-p.vertical*x 3| ≤ p.vertical*ε

private theorem ratio {a b d : ℝ} (pos : 0 < d) (h : |a-d*b| ≤ d*ε) :
    |a/d-b| ≤ ε := by
  rw [show a/d-b = (a-d*b)/d by field_simp,abs_div,abs_of_pos pos,div_le_iff₀ pos]
  exact h.trans_eq (mul_comm _ _)

theorem delta {x : Vec} (h : p.Sampled ε x) (i : Fin 4) :
    |p.residual x i - x i| ≤ ε := by
  obtain ⟨a,b,c,d⟩ := h
  fin_cases i
  · exact ratio p.width a
  · exact ratio p.width b
  · exact ratio p.depth c
  · exact ratio p.depth d

theorem five (center : p.Sampled ε 0) (corners : ∀ i, p.Sampled ε (axis i))
    (small : ε ≤ 1/20) (left : p.L.Clear) (right : p.R.Clear)
    (a : |p.L.window.tilt*p.L.horiz| ≤ 1) (b : |p.R.window.tilt*p.R.horiz| ≤ 1) :
    p.Precise ε :=
  ⟨⟨fun i => by simpa using p.delta center i,fun i => p.delta (corners i)⟩,small,left,right,a,b⟩

#print axioms five
end Pair
end TriangleTree.Crossing
