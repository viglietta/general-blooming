import SolverSampleShellOpaque
import SolverSampleLayoutBuild
import SolverBookLaunch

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

open Filter Topology
open Clear.Order.Layout (build cutSpine realized row_bounds col_bounds)
open Clear (chart_ok launch)

variable (I : SingleCut.Instance k) (S : Space r (Fintype.card (A I)))
  (T : Space r (Fintype.card (B I))) (w : |δ| ≤ 3) {t : ℝ}
  (g : 0 < t) (m : t ≤ r^140)

def actual : Source I r δ where
  S := S
  T := T
  w := w
  file := build I S T
  spine := cutSpine S.toSmall
  h := realized I S T w
  φ := Clear.first S T t
  pos := (chart_ok (binding I S T) g m).1
  acute := (chart_ok (binding I S T) g m).2.1

theorem fused (lo : r^2 ≤ δ) : (actual I S T w g m).Sealed where
  start := (launch S T w lo g m).start
  first := pow_pos S.pos 200
  last := sub_lt_self 1 (pow_pos S.pos 200)
  rows i := (row_bounds I S T i).2.2
  cols j := (col_bounds I S T j).2.2

theorem provision (lo : r^2 ≤ δ) :
    let M := (actual I S T w g m).model
    ∀ᶠ μ : ℝ in 𝓝 0, 0 < μ → ∃ f : M.Fits μ,
      M.Room μ ∧ Deform.BoundsBall (M.wrap f).carrier :=
  Template.ball _ (Source.clear _ (fused I S T w g m lo))

#print axioms actual
#print axioms provision
end TriangleTree.Book.Jacket.Grid
