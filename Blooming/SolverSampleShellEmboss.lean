import SolverSampleShellReady
import SolverSampleShellBall
import DividerPoseSafeAngle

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

open Mount (barAt fitted)
open Front (dial inclination)

def rowMark (i : A I) := fitted (rows I) X.S .left (orderL I i).isLt (X.on_row i)
  X.swing (dial r (home I) (.inl i))

def colMark (j : B I) := fitted (cols I) X.T .right (orderR I j).isLt (X.on_col j)
  Clear.unaltered (dial r (home I) (.inr j))

def rowAngle (i : A I) := inclination .left (barAt (rows I) X.S .left (orderL I i).isLt)
  (dial r (home I) (.inl i))

def colAngle (j : B I) := inclination .right (barAt (cols I) X.T .right (orderR I j).isLt)
  (dial r (home I) (.inr j))

theorem row_join (i : A I) :
    X.westMount.Register (X.rowMark i) (rowAxis i) 0 true false (X.rowAngle i) := by
  exact Mount.joined (q:=dial r (home I) (.inl i)) (rows I) X.S .left (orderL I i).isLt (X.on_row i) X.swing
      X.base X.west_order (by omega) (rowAxis i) (fun j => (X.west_in j).level)
      (X.west_stitch i) X.T (cols I) X.west_deck
      (Front.small_dial X.S.toSmall (Front.home_clear I) (.inl i))

theorem col_join (j : B I) :
    X.eastMount.Register (X.colMark j) (colAxis j) 0 false true (X.colAngle j) := by
  exact Mount.joined (q:=dial r (home I) (.inr j)) (cols I) X.T .right (orderR I j).isLt (X.on_col j) Clear.unaltered
      X.base X.east_order (by omega) (colAxis j) (fun i => (X.east_in i).level)
      (X.east_stitch j) X.S (rows I) X.east_deck
      (Front.small_dial X.T.toSmall (Front.home_clear I) (.inr j))

def model : Template I where
  L := X.westMount
  R := X.eastMount
  row := X.rowMark
  col := X.colMark
  φ := X.φ
  ψ := X.rowAngle
  χ := X.colAngle
  seam := X.seam
  rows := X.row_join
  cols := X.col_join

theorem row_vertex (i : A I) (j : Fin (rowTurns i+3)) :
    (X.model.row i).vertex j =
      X.swing.f (coords (Clear.leftAt X.S i (dial r (home I) (.inl i)) ((X.rowsAt i).corners j))) :=
  Mount.fitted_at (rows I) X.S .left (orderL I i).isLt (X.on_row i)
    X.swing (dial r (home I) (.inl i)) j

theorem col_vertex (j : B I) (i : Fin (colTurns j+3)) :
    (X.model.col j).vertex i =
      coords (Clear.rightAt X.T j (dial r (home I) (.inr j)) ((X.colsAt j).corners i)) :=
  Mount.fitted_at (cols I) X.T .right (orderR I j).isLt (X.on_col j)
    Clear.unaltered (dial r (home I) (.inr j)) i

#print axioms model
#print axioms row_vertex
#print axioms col_vertex
end Source
end TriangleTree.Book.Jacket.Grid
