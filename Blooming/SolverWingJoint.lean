import SolverWingMarks
import SolverFanNearJoint

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open Blade.Joint (Entry NearJoint CloseShared mark line)
open Blade.Joint.Error (Close)
open SaddleShell (Point)
open SaddleKin (coords V)
namespace Budget
variable {ι : Type} {a b : ι → Face} {r ε : ℝ} {e f : Entry a} {d o : V} {z : FreeNet.Spin}

theorem joint (h : SaddleMount.Pair.Small r)
    (hr : ε ≤ r^100) (pos : 0 < SaddleKin.sq d) (valid : FreeNet.Spin.valid d z)
    (init : ∀ q : V, f.start.f (coords q) = e.start.f (coords (FreeNet.turnAt d z o q)))
    {p q : Point}
    (axis : ∃ t u : ℝ, p = line d o t ∧ q = line d o u)
    (sep : 1 ≤ Book.Spine.sq (p-q))
    (c : Close (coords o) (radius r)) (x : Close p (radius r))
    (first : CloseShared b e f p ε) (last : CloseShared b e f q ε) :
    NearJoint b e f d o z (window r) (toll r) := by
  obtain ⟨t,u,rfl,rfl⟩ := axis
  have w := mark_lower sep
  have ne : t ≠ u := by
    intro eq
    rw [eq,sub_self,abs_zero] at w
    exact one_pos.not_ge w
  exact ⟨pos,valid,init,t,u,ε,ne,first,last,
    allowance_bound h hr w (mark_upper h c x)⟩

#print axioms joint
end Budget
end TriangleTree.Crossing
