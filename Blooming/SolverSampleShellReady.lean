import SolverSampleShellSeam
import SolverSampleShellConnection
import SolverSampleClipSides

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

open Clear (rowTrim colTrim)

def rowsAt (i : A I) := rowTrim X.S X.T X.w i (X.file.rows i)
def colsAt (j : B I) := colTrim X.S X.T X.w j (X.file.cols j)

theorem clipped {E : Type} [Fintype E] {n i m : ℕ} (G : Incidence E n)
    (S : Space r n) (d : SaddleKin.Side) (C : Chart m) (s : Interval)
    (e : C.side = d) (z : cyclic C.side C.corners)
    (h : ∀ p, C.contains p → Mount.source G S d (i:=i) p) :
    Mount.Ready G S d i (Clip.blade C s z).corners := by
  subst d
  have a := Clip.blade_convex C s z
  refine ⟨a,fun j => h _ (Clip.sub C s z ?_)⟩
  exact Clip.contains (Clip.blade C s z) a (subset_convexHull ℝ _ ⟨j,rfl⟩)

theorem on_row (i : A I) :
    Mount.Ready (rows I) X.S .left (orderL I i).val (X.rowsAt i).corners :=
  clipped (i:=(orderL I i).val) (rows I) X.S .left (rowChart X.S X.T X.w i)
    (X.file.rows i) rfl (Clear.rowCycle X.S X.T X.w i)
    (fun _ => Junction.rowSurface X.S X.T X.w i)

theorem on_col (j : B I) :
    Mount.Ready (cols I) X.T .right (orderR I j).val (X.colsAt j).corners :=
  clipped (i:=(orderR I j).val) (cols I) X.T .right (colChart X.S X.T X.w j)
    (X.file.cols j) rfl (Clear.colCycle X.S X.T X.w j)
    (fun _ => Junction.colSurface X.S X.T X.w j)

def rowAxis (i : A I) := (Layout.support .left (orderL I)).atSide (some i)
def colAxis (j : B I) := (Layout.support .right (orderR I)).atSide (some j)

theorem second (m : ℕ) :
    ((0:Fin (m+3))+1) = (0:Fin (m+2)).succ := by
  apply Fin.ext
  have w : (0:Fin (m+3)) ≠ Fin.last (m+2) := by
    intro e
    have z := congrArg Fin.val e
    simp [Fin.val_last] at z
  rw [Fin.val_add_one,ite_eq_right w]
  rfl

theorem west_stitch (i : A I) :
    Mount.Stitched true X.west (rowAxis i) (X.rowsAt i).corners := by
  intro f
  cases f
  · exact X.h.rows.near i
  change X.west (rowAxis i+1) = coords ((X.rowsAt i).corners (0+1))
  rw [second]
  exact (congrArg X.file.left (next_val .left (orderL I) (some i))).trans (X.h.rows.far i)

theorem east_stitch (j : B I) :
    Mount.Stitched false X.east (colAxis j) (X.colsAt j).corners := by
  intro f
  cases f
  · change X.east (colAxis j+1) = coords ((X.colsAt j).corners 0)
    exact (congrArg X.file.right (next_val .right (orderR I) (some j))).trans (X.h.cols.far j)
  change X.east (colAxis j) = coords ((X.colsAt j).corners (0+1))
  rw [second]
  exact X.h.cols.near j

#print axioms on_row
#print axioms on_col
#print axioms west_stitch
#print axioms east_stitch
end Source
end TriangleTree.Book.Jacket.Grid
