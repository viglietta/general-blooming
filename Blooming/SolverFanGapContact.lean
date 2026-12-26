import SolverFanGapSeam
import SolverFanGapLabels

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell Set
open scoped Classical
set_option maxHeartbeats 340000
set_option maxRecDepth 4096

namespace Page
variable {ι : Type} {n : ℕ} {μ : ℝ} (W : Page ι n μ)
open Quilt

theorem base_closed : ¬ W.layout.free W.base :=
  fun p => p none rfl

theorem edge_closed (i : ι) : ¬ W.layout.free (W.atEdge i) :=
  fun p => p (some i) rfl

theorem avoids (h : W.Fits) (i : ι) :
    Disjoint (Block.wall W.root W.base) (Block.solid (W.tip i)) := by
  have d : Disjoint (Block.wall W.root W.base) (Block.wall W.root (W.atEdge i)) := by
    apply Quilt.not_adjacent
    · rw [W.root.left]
      intro t
      have e := W.layout.gap (some i) none
      exact e (by change W.atEdge i + 1 = W.base; rw [← t,sub_add_cancel])
    · rw [W.root.right]
      exact W.layout.gap none (some i)
    intro t
    have e : (none : Option ι) = some i := W.layout.inj t
    cases e
  rw [Set.disjoint_left]
  intro y a b
  have m : y ∈ Block.solid W.root := by
    rw [Block.wall_eq] at a
    obtain ⟨x,k,rfl⟩ := a
    exact ⟨x,k.1,rfl⟩
  exact Set.disjoint_left.mp d a (h.meet i ⟨m,b⟩)

#print axioms avoids
end Page
end TriangleTree.Book.Jacket
