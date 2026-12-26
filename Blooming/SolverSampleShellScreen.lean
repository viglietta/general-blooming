import SolverSampleShellFar
import SolverSampleShellSlope
import SolverBookHingeAxial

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

include h in
theorem bridge_stop {P : Point} (p : margin I X.S X.T ≤ value I X.S X.T P) :
    Template.Track.axial X.model P ≤ -(r^200) := by
  have a : ∀ i < 2*Fintype.card (B I)+2, margin I X.S X.T ≤ value I X.S X.T (X.file.right i) := by
    rw [h]
    exact fun _ e => right_bound I X.S X.T e
  have e : value I X.S X.T (X.file.right (2*Fintype.card (B I)+2)) = margin I X.S X.T /2 ∧
      value I X.S X.T (X.file.right (2*Fintype.card (B I)+3)) = margin I X.S X.T /2 := by
    rw [h]
    exact equal I X.S X.T
  exact X.base.far_axis X.eastPoly X.file.right X.east_vertex a e P p

include h m in
theorem axial : Template.Track.Axial (X.track v θ) X.model (r^200) where
  west _ p := X.bridge_stop h (X.west_stop h m θ p)
  rows i _ p := X.bridge_stop h (X.row_stop h m v θ i p)
  cols j _ p := X.bridge_stop h (X.col_stop h v j p)

#print axioms axial
end Source
end TriangleTree.Book.Jacket.Grid
