import SolverSampleShellInner
import SolverSampleLayoutBlades
import SolverSampleLayoutPlane
import SolverBookHingeSpin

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

open Crossing Clear.Order.Layout Clear.Order.Layout.Axis Balance.Zigzag

namespace Source
variable (X : Source I r δ)

variable (h : X.file = build I X.S X.T)
    (m : Separated r (leftChain (K:=I) X.S))
    (v : Blade I → ℝ) (θ : ℝ)

include h m in
theorem west_axis (i) : margin I X.S X.T ≤ value I X.S X.T (X.west i) := by
  change margin I X.S X.T ≤ value I X.S X.T (X.file.left i.val)
  rw [h]
  exact left_bound I X.S X.T m i.isLt

theorem clear_board {n : ℕ} {a c : V} {u : Fin (n+1) → Point}
    (G : Base r a c) (e : 2 ≤ n) (w : Clear.Order.strict .left u)
    (z : ∀ j, Front.depth r (SaddleKin.point (u j)) = 0)
    (l : ∀ i, cut r a c ≤ depth a c (SaddleKin.point (u i)))
    {θ : ℝ} {P : Point} (p : P ∈ (G.left (G.board e w) θ).sheet) :
    cut r a c ≤ depth a c (SaddleKin.point P) := by
  have eq : (G.left (G.board e w) θ).sheet =
      (Clear.opened G.back θ).f '' convexHull ℝ (Set.range u) :=
    sheet_image _ _ u (fun j =>
      G.board_at e w (Clear.opened G.back θ) (b:=true) j (z j))
  rw [eq] at p
  obtain ⟨Q,h,rfl⟩ := p
  change cut r a c ≤ depth a c ((Clear.swing a c θ).move (SaddleKin.point Q))
  rw [invariant G.back]
  apply sub_nonneg.mp
  exact Deck.nonneg (signed_test a c (cut r a c)) (by
    rintro _ ⟨j,rfl⟩
    exact sub_nonneg.mpr (l j)) h

include h m in
theorem west_stop {P : Point} (p : P ∈ (X.left θ).sheet) :
    margin I X.S X.T ≤ value I X.S X.T P :=
  clear_board X.base (by omega) X.west_order (fun j => (X.west_in j).level)
    (X.west_axis h m) (θ:=θ) p

include h m in
theorem row_stop (i : A I) {P : Point} (p : P ∈ (X.row θ i (v (.inl i))).sheet) :
    margin I X.S X.T ≤ value I X.S X.T P := by
  have w (j) :
      (X.row θ i (v (.inl i))).vertex j =
        (Clear.opened X.base.back θ).f
          (coords (Clear.leftAt X.S i (v (.inl i)) ((X.rowsAt i).corners j))) :=
    Mount.fitted_at (rows I) X.S .left (orderL I i).isLt (X.on_row i)
      (Clear.opened X.base.back θ) (v (.inl i)) j
  obtain ⟨Q,a,rfl⟩ := blade_image _ (Clear.spatialL X.S X.T v θ (some i))
    (X.rowsAt i) (X.on_row i).order w p
  change (Clear.rowTrim X.S X.T X.w i (X.file.rows i)).contains Q at a
  rw [h] at a
  have b := left_blade (p:=Q) X.S X.T X.w m i (v (.inl i)) a
  change margin I X.S X.T ≤ depth (footL I X.S) (footR I X.T)
    ((Clear.swing (footL I X.S) (footR I X.T) θ).move (Clear.leftAt X.S i (v (.inl i)) Q))
  rw [invariant X.base.back]
  exact shrink4 (positive I X.S X.T) b

include h in
theorem col_stop (j : B I) {P : Point} (p : P ∈ (X.col j (v (.inr j))).sheet) :
    margin I X.S X.T ≤ value I X.S X.T P := by
  have w (i) :
      (X.col j (v (.inr j))).vertex i =
        coords (Clear.rightAt X.T j (v (.inr j)) ((X.colsAt j).corners i)) :=
    Mount.fitted_at (cols I) X.T .right (orderR I j).isLt (X.on_col j)
      Clear.unaltered (v (.inr j)) i
  obtain ⟨Q,a,rfl⟩ := blade_image _ (Clear.localR X.T v (some j))
    (X.colsAt j) (X.on_col j).order w p
  change (Clear.colTrim X.S X.T X.w j (X.file.cols j)).contains Q at a
  rw [h] at a
  have b := right_blade (p:=Q) X.S X.T X.w j (v (.inr j)) a
  exact blade_margin I X.S X.T (y:=Clear.rightAt X.T j (v (.inr j)) Q) b

#print axioms west_stop
#print axioms row_stop
#print axioms col_stop

end Source
end TriangleTree.Book.Jacket.Grid
