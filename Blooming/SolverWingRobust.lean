import SolverWingShift
import SolverWingWitness

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

namespace Pair
variable {p : Pair} {ε δ : ℝ}

theorem Precise.tight (a : p.Precise (6*ε/5)) (s : Sample) (tilt : |s.window.tilt*s.horiz| ≤ 1)
    {x : Vec} (h : p.residual x = 0) :
    |s.window.depth * (s.weights x).a + s.window.excess - s.level| ≤ 4*ε := by
  obtain ⟨u,_,uniq,b⟩ := a.near.interior_zero a.small
  rw [uniq x h,s.depth]
  rw [show s.level + u s.height - s.window.tilt * (s.horiz * u s.along) - s.level =
      u s.height - s.window.tilt * s.horiz * u s.along by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have m := mul_le_of_le_one_left (abs_nonneg (u s.along)) tilt
  linarith only [m,(b s.height).1,(b s.along).1]

theorem Shift.witness {α : Type} {P : α → Face} {i j : α}
    (h : Shift p (P i) (P j) δ ε) (ne : i ≠ j) :
    Witness P ε p.L.level p.R.level p.L.window.excess p.R.window.excess :=
  ⟨(p.move (P i) (P j)).trial h.precise.ready rfl rfl ne,fun _ e _ =>
    ⟨h.precise.tight _ h.base.tiltL e,h.precise.tight _ h.base.tiltR e⟩⟩

#print axioms Shift.witness
end Pair
end TriangleTree.Crossing
