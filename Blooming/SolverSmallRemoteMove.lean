import SolverBookHingeSpin
import SolverSampleShellInner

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

open Clear Set

variable (v : Blade I → ℝ) (θ : ℝ)

theorem west_move {p : Point} (h : p ∈ (X.left θ).sheet) :
    p ∈ (opened X.base.back θ).f '' convexHull ℝ (range X.west) := by
  have e (j) : (X.left θ).vertex j = (opened X.base.back θ).f (X.west j) :=
    X.base.board_at (by omega) X.west_order _ (b:=true) j (X.west_in j).level
  rw [sheet_image _ _ _ e] at h
  exact h

theorem row_move (i : A I) {P : Point} (p : P ∈ (X.row θ i (v (.inl i))).sheet) :
    ∃ Q, (X.rowsAt i).contains Q ∧ (opened X.base.back θ).f (coords (leftAt X.S i (v (.inl i)) Q)) = P := by
  have w (j) :
      (X.row θ i (v (.inl i))).vertex j =
        (Clear.opened X.base.back θ).f
          (coords (Clear.leftAt X.S i (v (.inl i)) ((X.rowsAt i).corners j))) :=
    Mount.fitted_at (rows I) X.S .left (orderL I i).isLt (X.on_row i)
      (Clear.opened X.base.back θ) (v (.inl i)) j
  exact blade_image _ (Clear.spatialL X.S X.T v θ (some i))
    (X.rowsAt i) (X.on_row i).order w p

theorem col_move (j : B I) {P : Point} (p : P ∈ (X.col j (v (.inr j))).sheet) :
    ∃ Q, (X.colsAt j).contains Q ∧ coords (rightAt X.T j (v (.inr j)) Q) = P := by
  have w (i) :
      (X.col j (v (.inr j))).vertex i =
        coords (Clear.rightAt X.T j (v (.inr j)) ((X.colsAt j).corners i)) :=
    Mount.fitted_at (cols I) X.T .right (orderR I j).isLt (X.on_col j)
      Clear.unaltered (v (.inr j)) i
  exact blade_image _ (Clear.localR X.T v (some j))
    (X.colsAt j) (X.on_col j).order w p

#print axioms row_move
#print axioms col_move
end Source
end TriangleTree.Book.Jacket.Grid
