import SolverSampleShellLinked

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample Layout Spread
set_option maxHeartbeats 340000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512

variable {k : ℕ} {I : SingleCut.Instance k} {μ : ℝ}

namespace Casing
variable (C : Casing I μ)

structure Apart : Prop where
  rows : ∀ i j, i ≠ j → Disjoint (Block.solid (C.rows i)) (Block.solid (C.rows j))
  cols : ∀ i j, i ≠ j → Disjoint (Block.solid (C.cols i)) (Block.solid (C.cols j))
  west : ∀ i, Disjoint (Block.solid (C.rows i)) (Block.solid C.R)
  east : ∀ j, Disjoint (Block.solid C.L) (Block.solid (C.cols j))
  cross : ∀ i j, Disjoint (Block.solid (C.rows i)) (Block.solid (C.cols j))

variable {C}

theorem Apart.spine (r : C.Apart) :
    C.left.solid ∩ C.right.solid ⊆ Block.solid C.L ∩ Block.solid C.R := by
  rintro P ⟨a,b⟩
  rcases a with a|a
  · rcases b with b|b
    · exact ⟨a,b⟩
    obtain ⟨j,w⟩ := Set.mem_iUnion.mp b
    exact (Set.disjoint_left.mp (r.east j) a w).elim
  obtain ⟨i,v⟩ := Set.mem_iUnion.mp a
  rcases b with b|b
  · exact (Set.disjoint_left.mp (r.west i) v b).elim
  obtain ⟨j,w⟩ := Set.mem_iUnion.mp b
  exact (Set.disjoint_left.mp (r.cross i j) v w).elim

end Casing

namespace Template
variable (M : Template I) (f : M.Fits μ)

theorem closure (a : (M.wrap f).Apart) : (M.wrap f).Closed where
  rows := ⟨fun i u z _ _ => (M.row_linked f i).zip u z,
    fun i => (M.row_linked f i).contact,a.rows⟩
  cols := ⟨fun j u z _ _ => (M.col_linked f j).zip u z,
    fun j => (M.col_linked f j).contact,a.cols⟩
  seam u z _ _ := (M.seam_linked f).zip u z
  contact := a.spine.trans (M.seam_linked f).contact

theorem closed_ball (a : (M.wrap f).Apart) :
    Deform.BoundsBall (M.wrap f).carrier :=
  (M.wrap f).solid (M.closure f a)

#print axioms closure
#print axioms closed_ball
end Template
end TriangleTree.Book.Jacket
