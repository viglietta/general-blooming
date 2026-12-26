import SolverBookOutputClosure
import SolverBookPointLabels
import SolverSampleShellProject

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

structure Source (I : SingleCut.Instance k) (r δ : ℝ) where
  S : Space r (Fintype.card (A I))
  T : Space r (Fintype.card (B I))
  w : |δ| ≤ 3
  file : Output.CutBook I
  spine : Interval
  h : Output.Closure file S T w spine
  φ : ℝ
  pos : 0 < φ
  acute : φ ≤ Real.pi/2

namespace Source
variable (X : Source I r δ)

theorem base : Base r (footL I X.S) (footR I X.T) :=
  ⟨binding I X.S X.T,(Clear.hinge_line X.S X.T).start,(Clear.hinge_line X.S X.T).stop⟩

def west : Fin (2*Fintype.card (A I)+3+1) → Point :=
  corner X.file.left (Fintype.card (A I))
def east : Fin (2*Fintype.card (B I)+3+1) → Point :=
  corner X.file.right (Fintype.card (B I))

theorem west_order : Clear.Order.strict .left X.west :=
  Clear.Order.all _ _ X.h.rows.geometry.edges

theorem east_order : Clear.Order.strict .right X.east :=
  Clear.Order.all _ _ X.h.cols.geometry.edges

def westPoly := X.base.board (by omega) X.west_order
def eastPoly := X.base.board (by omega) X.east_order

def swing := Clear.opened X.base.back X.φ
def westMount := X.base.left X.westPoly X.φ
def eastMount := X.base.right X.eastPoly

theorem west_in (j) :
    Clear.Supported r (footL I X.S) (footR I X.T) (SaddleKin.point (X.west j))
      (Clear.leftPins X.S X.T) :=
  Clear.left_axis (Clear.hinge_line X.S X.T) (Clear.left_set X.S X.T Set.Subset.rfl)
    (X.h.rows.geometry.contained j.val j.isLt)

theorem east_in (j) :
    Clear.Supported r (footL I X.S) (footR I X.T) (SaddleKin.point (X.east j))
      (Clear.rightPins X.S X.T) :=
  Clear.right_axis (Clear.hinge_line X.S X.T) (Clear.right_set X.S X.T Set.Subset.rfl)
    (X.h.cols.geometry.contained j.val j.isLt)

theorem west_deck (j) :
    X.west j ∈ Junction.deck (rows I) X.S X.T .left (cols I) := by
  apply convexHull_mono (s:=Clear.leftPins X.S X.T) _ (X.h.rows.geometry.contained j.val j.isLt)
  rintro z (e|e)
  · rw [e]; exact .inr (Deck.has_foot _ _ _)
  exact .inl e

theorem east_deck (j) :
    X.east j ∈ Junction.deck (cols I) X.T X.S .right (rows I) := by
  apply convexHull_mono (s:=Clear.rightPins X.S X.T) _ (X.h.cols.geometry.contained j.val j.isLt)
  rintro z (e|e)
  · rw [e]; exact .inr (Deck.has_foot _ _ _)
  exact .inl e

theorem west_vertex (j) :
    X.westMount.vertex j = X.swing.f (X.west j) :=
  X.base.board_at (by omega) X.west_order X.swing (b:=true) j (X.west_in j).level

theorem east_vertex (j) : X.eastMount.vertex j = X.east j :=
  X.base.board_at (by omega) X.east_order Clear.unaltered (b:=false) j (X.east_in j).level

#print axioms west_deck
#print axioms east_deck
#print axioms west_vertex
#print axioms east_vertex
end Source
end TriangleTree.Book.Jacket.Grid
