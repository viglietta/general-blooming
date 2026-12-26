import SolverSampleShellEmboss
import SolverFanBallBlend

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

open Set

theorem blend (E : Placement) : Fill.Blend E.f := by
  intro a b e x y
  rw [show a = 1-b by linarith only [e]]
  exact E.affine x y b

theorem sheet_image {n : ℕ} (A : Mounted n) (E : Placement)
    (v : Fin (n+1) → Point) (w : ∀ i, A.vertex i = E.f (v i)) :
    A.sheet = E.f '' convexHull ℝ (range v) := by
  rw [Mounted.sheet,show A.vertex = E.f ∘ v from funext w,Set.range_comp,(blend E).hull]

theorem blade_image {n : ℕ} (A : Mounted (n+2)) (E : Placement)
    (F : Chart n) (c : cyclic F.side F.corners)
    (w : ∀ i, A.vertex i = E.f (coords (F.corners i))) {P : Point} (p : P ∈ A.sheet) :
    ∃ U, F.contains U ∧ E.f (coords U) = P := by
  rw [sheet_image A E (coords ∘ F.corners) w] at p
  obtain ⟨u,m,e⟩ := p
  refine ⟨SaddleKin.point u,Clip.contains F c ?_,e⟩
  apply convexHull_mono _ m
  rintro _ ⟨j,rfl⟩
  exact ⟨j,rfl⟩

namespace Source
variable (X : Source I r δ)

open Front (dial)

theorem west_sheet : X.model.L.sheet = X.swing.f '' convexHull ℝ (range X.west) :=
  sheet_image _ X.swing _ X.west_vertex

theorem east_sheet : X.model.R.sheet = convexHull ℝ (range X.east) := by
  have h : X.model.R.vertex = X.east := funext X.east_vertex
  exact congrArg (fun v => convexHull ℝ (range v)) h

theorem row_sheet (i : A I) {P : Point} (p : P ∈ (X.model.row i).sheet) :
    ∃ U, (X.rowsAt i).contains U ∧
      X.swing.f (coords (Clear.leftAt X.S i (dial r (home I) (.inl i)) U)) = P :=
  blade_image (X.model.row i) (Clear.spatialL X.S X.T (dial r (home I)) X.φ (some i))
    (X.rowsAt i) (X.on_row i).order (X.row_vertex i) p

theorem col_sheet (j : B I) {P : Point} (p : P ∈ (X.model.col j).sheet) :
    ∃ U, (X.colsAt j).contains U ∧
      coords (Clear.rightAt X.T j (dial r (home I) (.inr j)) U) = P :=
  blade_image (X.model.col j) (Clear.localR X.T (dial r (home I)) (some j))
    (X.colsAt j) (X.on_col j).order (X.col_vertex j) p

#print axioms west_sheet
#print axioms east_sheet
#print axioms row_sheet
#print axioms col_sheet
end Source
end TriangleTree.Book.Jacket.Grid
