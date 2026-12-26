import SolverWingTrial
import SolverWingClear

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

namespace Pair
variable {p : Pair} {ε : ℝ}

structure Precise (p : Pair) (ε : ℝ) : Prop where
  near : Near p.residual ε
  small : ε ≤ 1/20
  left : p.L.Clear
  right : p.R.Clear
  tiltL : |p.L.window.tilt*p.L.horiz| ≤ 1
  tiltR : |p.R.window.tilt*p.R.horiz| ≤ 1

theorem Precise.ready (a : p.Precise ε) : p.Ready :=
  ⟨⟨fun i => (a.near.origin i).trans a.small,
    fun i j => (a.near.basis i j).trans a.small⟩,a.left,a.right⟩

theorem Precise.error (a : p.Precise ε) (s : Sample) (tilt : |s.window.tilt*s.horiz| ≤ 1)
    {x : Vec} (h : p.residual x = 0) :
    |s.window.depth * (s.weights x).a + s.window.excess - s.level| ≤ 4*ε := by
  obtain ⟨u,_,uniq,b⟩ := a.near.interior_zero a.small
  rw [uniq x h,s.depth]
  rw [show s.level + u s.height - s.window.tilt * (s.horiz * u s.along) - s.level =
      u s.height - s.window.tilt * s.horiz * u s.along by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have m := mul_le_of_le_one_left (abs_nonneg (u s.along)) tilt
  linarith only [m,(b s.height).1,(b s.along).1,a.near.nonneg]

#print axioms Precise.error
end Pair
end TriangleTree.Crossing
