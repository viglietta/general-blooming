import SolverWingExperiment

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open Book

namespace Experiment
variable {α : Type} {P : α → Face} {r σ ε u v F G d : ℝ}
    {E L R J K : Type} [Fintype E] [Fintype L] [Fintype R]
    [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]

theorem centered (e : Experiment P r σ ε (σ*u) (σ*v) F G d d)
    (a : |σ*u| ≤ r^44) (b : |σ*v| ≤ r^44) :
    Witness P ε (F/σ-(u-v)/2) (G/σ-(u-v)/2) (r^44*d/σ) (r^44*d/σ) := by
  have eq (A : ℝ) : σ*(A/σ-(u-v)/2) = A-(σ*u-σ*v)/2 := by
    rw [mul_sub,mul_div_cancel₀ _ e.zoom.ne']
    ring
  have ok (A : ℝ) (x : 0 ≤ A) (y : A ≤ 20000*r^44) :
      |σ*(A/σ-(u-v)/2)| ≤ 30000*r^44 := by
    rw [eq,abs_le]
    constructor <;> linarith only [x,y,abs_le.mp a,abs_le.mp b,pow_pos e.positive 44]
  exact e.read _ _ (ok F e.low e.capL) (ok G e.high e.capR) (by rw [neg_mul,eq,eq]; ring)

theorem check (e : Experiment P r σ ε (σ*u) (σ*v) F G d d)
    (a : |σ*u| ≤ r^44) (b : |σ*v| ≤ r^44)
    (M : Machine E L R J K) (s : J → ℝ) (t : K → ℝ) (z : ℝ) (i : E)
    (bound : 4*ε ≤ M.slack/8) (gap : M.gap s t z i = u-v) (offset : r^44*d/σ = M.slack/16) :
    ∃ T : Trial P, M.Check s t z T i :=
  (e.centered a b).guard M s t z i (div_nonneg e.low e.zoom.le)
    (div_nonneg e.high e.zoom.le) bound (by rw [gap]) (by rw [gap]) offset offset

#print axioms check
end Experiment
end TriangleTree.Crossing
