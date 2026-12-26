import SolverFanBallLabelCover

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell Set
open scoped Classical
set_option maxHeartbeats 340000
set_option maxRecDepth 4096

open Growth Growth.Cover Output
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample
open FanSample.Deck (vertices)
open Clear.Order.Layout (Tile)
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

namespace Casing
variable {k : ℕ} {I : SingleCut.Instance k} {μ : ℝ} (C : Casing I μ)

theorem containsL : Block.skin C.L C.left.layout.free ⊆ C.carrier :=
  fun _ h => .inl (.inl h)
theorem containsR : Block.skin C.R C.right.layout.free ⊆ C.carrier :=
  fun _ h => .inr (.inl h)
theorem containsRow (i : A I) :
    Block.skin (C.rows i) (fun j => j ≠ 0) ⊆ C.carrier :=
  fun _ h => .inl (.inr (mem_iUnion.mpr ⟨i,h⟩))
theorem containsCol (j : B I) :
    Block.skin (C.cols j) (fun i => i ≠ 0) ⊆ C.carrier :=
  fun _ h => .inr (.inr (mem_iUnion.mpr ⟨j,h⟩))

theorem board_subset {z : ℝ} (a : z = 0 ∨ z = 1) (t : Tag I) :
    convexHull ℝ (vertices (C.board z t)) ⊆ C.carrier := by
  unfold board
  rcases piece I t with (⟨i,x⟩|⟨j,y⟩)|(i|j)
  · exact Subset.trans (Block.panel_subset (C.rows i)
      (Fill.rays (n:=rowTurns i+2) (by omega)) _ a x) (C.containsRow i)
  · exact Subset.trans (Block.panel_subset (C.cols j)
      (Fill.rays (n:=colTurns j+2) (by omega)) _ a y) (C.containsCol j)
  · exact Subset.trans (Block.panel_subset C.L (Fill.hubs .left (left_size I)) _ a i)
      C.containsL
  exact Subset.trans (Block.panel_subset C.R (Fill.hubs .right (right_size I)) _ a j)
    C.containsR

theorem link_subset : Fill.union C.link ⊆ C.carrier :=
  Subset.trans (Block.strip_subset C.R C.right.layout.free (Border.bridge _)
    ((Border.right_iff (orderR I) _).mpr (.inl rfl))) C.containsR

theorem rim_subset (p : Outer I) : Fill.union (C.rim p) ⊆ C.carrier := by
  rcases p with ((⟨i,x⟩|⟨j,y⟩)|(i|j))|(i|j)
  · exact Subset.trans (Block.strip_subset (C.rows i) (fun v => v ≠ 0) (Border.turn x)
      ((Border.fan_iff _).mpr (.inr ⟨_,rfl⟩))) (C.containsRow i)
  · exact Subset.trans (Block.strip_subset (C.cols j) (fun v => v ≠ 0) (Border.turn y)
      ((Border.fan_iff _).mpr (.inr ⟨_,rfl⟩))) (C.containsCol j)
  · exact Subset.trans (Block.strip_subset (C.rows i) (fun v => v ≠ 0) (Fin.last _)
      ((Border.fan_iff _).mpr (.inl rfl))) (C.containsRow i)
  · exact Subset.trans (Block.strip_subset (C.cols j) (fun v => v ≠ 0) (Fin.last _)
      ((Border.fan_iff _).mpr (.inl rfl))) (C.containsCol j)
  · exact Subset.trans (Block.strip_subset C.L C.left.layout.free (Border.left i)
      ((Border.left_iff (orderL I) _).mpr ⟨_,rfl⟩)) C.containsL
  exact Subset.trans (Block.strip_subset C.R C.right.layout.free (Border.right j)
    ((Border.right_iff (orderR I) _).mpr (.inr ⟨_,rfl⟩))) C.containsR

theorem contained : Fill.union C.surface ⊆ C.carrier := by
  apply iUnion_subset
  rintro (((i|j)|i)|⟨p,j⟩)
  · exact C.board_subset (.inl rfl) i
  · exact Subset.trans (subset_iUnion (fun t => convexHull ℝ (vertices (C.link t))) j)
      C.link_subset
  · exact C.board_subset (.inr rfl) i
  exact Subset.trans (subset_iUnion (fun t => convexHull ℝ (vertices (C.rim p t)))
    (orient (select I p).1 j)) (C.rim_subset p)

theorem exact_surface : Fill.union C.surface = C.carrier :=
  Set.Subset.antisymm C.contained C.cover

theorem ball (a : C.Closed) :
    Deform.BoundsBall (⋃ i : Skin I, convexHull ℝ (vertices (C.surface i))) := by
  change Deform.BoundsBall (Fill.union C.surface)
  rw [C.exact_surface]
  exact C.solid a

#print axioms exact_surface
#print axioms ball
end Casing
end TriangleTree.Book.Jacket
