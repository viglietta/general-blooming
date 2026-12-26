import SolverDeformHub
import SolverDeformBall

noncomputable section
namespace TriangleTree.Deform
open SaddleShell (Point)
open scoped NNReal Classical
open Metric Set
set_option maxHeartbeats 240000

variable {α : Type} {p q : α → Point} {s : ℝ}

variable [Fintype α] {K : Set (Set α)} {d ε : ℝ}

namespace Marks

def position (M : Marks α) (p : α → Point) (d ε : ℝ) := M.removeFlat p (min (d/4) ε)

theorem perturb (M : Marks α) (fixed : M.Anchored p)
    (hd : 0 < d) (he : 0 < ε) (g : Gap K p d) (h : BoundsBall (mesh K p)) :
    let q := M.position p d ε
    General q ∧ M.Same p q ∧ (∀ i, dist (q i) (p i) < ε) ∧
      BoundsBall (mesh K q) ∧ Gap K q (d/2) ∧ ∃ U, Moves K p q U := by
  have b : 0 < min (d/4) ε := lt_min (by positivity) he
  obtain ⟨r,t,a⟩ := M.removed fixed b
  have e (i : α) : dist (M.position p d ε i) (p i) ≤ d/4 :=
    (t i).le.trans (min_le_left _ _)
  exact ⟨r,a,fun i => (t i).trans_le (min_le_right _ _),
    g.ball e h,g.survives e,g.realize e⟩

#print axioms perturb
end Marks
end TriangleTree.Deform
