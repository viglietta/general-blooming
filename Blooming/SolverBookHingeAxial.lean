import SolverBookHingeSpaced

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample Layout Spread
set_option maxHeartbeats 200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512

variable {k : ℕ} {I : SingleCut.Instance k} {μ : ℝ}
open HingeTurn

namespace Template.Track
open TriangleTree.Blade (source)

def axial (M : Template I) (P : Point) :=
  line (M.R.shape.normal (Spread.link _) 0) (source M.R.E P)

structure Axial (D : Track I) (M : Template I) (η : ℝ) : Prop where
  west : ∀ P ∈ (M.L.swap D.L).sheet, axial M P ≤ -η
  rows : ∀ i P, P ∈ ((M.row i).swap (D.U i)).sheet → axial M P ≤ -η
  cols : ∀ j P, P ∈ ((M.col j).swap (D.V j)).sheet → axial M P ≤ -η

theorem axial_difference (M : Template I) (P Q : Point) :
    axial M P - axial M Q ≤ 4 * dist P Q := by
  have w := closer M.R.E (source M.R.E P) (source M.R.E Q)
  rw [TriangleTree.Blade.source_spec,TriangleTree.Blade.source_spec] at w
  unfold axial
  linarith only [w,line_le (M.R.shape.normal (Spread.link _) 0)
    (source M.R.E P) (source M.R.E Q)]

#print axioms axial_difference
end Template.Track
end TriangleTree.Book.Jacket
