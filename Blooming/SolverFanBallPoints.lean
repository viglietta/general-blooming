import SolverSampleShellEmboss
import SolverFanBallProperties

noncomputable section
namespace TriangleTree.Book.Jacket.Grid
open SaddleShell
open SaddleKin (V coords)
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FanSample Attach Comparisons Comparisons.Wing
open FanSample.Clip (Interval)
open Clear.Order.Layout (corner upper)
open scoped Classical
set_option maxHeartbeats 255000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512

variable {k : ℕ} {I : SingleCut.Instance k} {r δ : ℝ}

namespace Source
variable (X : Source I r δ)

open Growth Growth.Cover Casing Output
open TriangleTree.Blade.Joint (Corner)
open Clear.Order.Layout (Tile)
open Front (dial)
open FanSample.Deck (vertices)
open Crossing (transport)
open Set
variable {μ : ℝ} (f : X.model.Fits μ) (a : (X.model.wrap f).Closed)

open FanSample Layout Spread

theorem left_point (i : LeftIndex I) :
    (X.model.wrap f).position (false,leftID I i) = X.swing.f (X.west i) := by
  change Block.mark (X.model.wrap f).L i 0 0 = _
  rw [← X.west_vertex]
  exact Mounted.pin_zero X.model.L (x:=f.L)
    (h:=left_bound (orderL I) (orderR I) _ _ _ f.L f.R f.seam f.rows) i

include a

theorem right_point (i : RightIndex I) :
    (X.model.wrap f).position (false,rightID I i) = X.east i := by
  change (X.model.wrap f).vertex 0 (rightID I i) = _
  rw [Casing.vertex_right _ a ⟨le_rfl,zero_le_one⟩,← X.east_vertex]
  exact Mounted.pin_zero X.model.R (x:=f.R)
    (h:=right_bound (orderR I) _ f.seam f.cols) i

theorem row_point (i : A I) (j : Fin (rowTurns i+3)) :
    (X.model.wrap f).position (false,rowID I i j) =
      X.swing.f (coords (Clear.leftAt X.S i (dial r (home I) (.inl i)) ((X.rowsAt i).corners j))) := by
  change (X.model.wrap f).vertex 0 (rowID I i j) = _
  rw [Casing.vertex_row _ a ⟨le_rfl,zero_le_one⟩,← X.row_vertex]
  exact Mounted.pin_zero (X.model.row i) (x:=f.row i)
    (h:=fan_bound _ _ ((support .left (orderL I)).atSide (some i)) true f.L (f.row i) (f.rows i)) j

theorem col_point (i : B I) (j : Fin (colTurns i+3)) :
    (X.model.wrap f).position (false,colID I i j) =
      coords (Clear.rightAt X.T i (dial r (home I) (.inr i)) ((X.colsAt i).corners j)) := by
  change (X.model.wrap f).vertex 0 (colID I i j) = _
  rw [Casing.vertex_col _ a ⟨le_rfl,zero_le_one⟩,← X.col_vertex]
  exact Mounted.pin_zero (X.model.col i) (x:=f.col i)
    (h:=fan_bound _ _ ((support .right (orderR I)).atSide (some i)) false f.R (f.col i) (f.cols i)) j

#print axioms left_point
#print axioms right_point
#print axioms row_point
#print axioms col_point
end Source
end TriangleTree.Book.Jacket.Grid
