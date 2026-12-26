import SolverFanShiftBook
import SolverSampleLayoutBuild

noncomputable section
namespace TriangleTree.Book.Output
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample Attach
open Clear (Key ambient first finish rowTrim colTrim)
open Clear.Order.Layout (Tile face spine decode)
open FanSample.Deck (Pt vertices)
open FanSample.Clip (Interval)
open Crossing (transport)
open scoped Classical
set_option maxHeartbeats 375000
set_option synthInstance.maxSize 512
set_option maxRecDepth 4096

open Clear.Order.Layout (build realized row_bounds col_bounds spine_bounds)
open TriangleTree.Blade.Joint (PrivateInteriors)
open Crossing (BoardSize)
variable {k : ℕ} {r t : ℝ} (I : SingleCut.Instance k)
    (S : Space r (Fintype.card (A I))) (T : Space r (Fintype.card (B I)))
    (b : BoardSize I r (bound I)) {rule : SaddleShell.ContactPolicy}

open CutBook (hubL hubR)
open TriangleTree.Blade.Joint (Shift Corner Corners)
variable {α : Type} {D : FiniteDrawing.Data α} {j : Tag I → α}
    {x y : Tag I → Face} {n : SaddleShell.Point} {w : ℝ}

theorem built_shift (pos : 0 < t) (small : t ≤ r^140)
    (u : Shift ((build I S T).start S T b.modest t) ((build I S T).stop S T b.modest) x y r)
    (fixedL : x (hubL I) = (build I S T).start S T b.modest t (hubL I))
    (fixedR : x (hubR I) = (build I S T).start S T b.modest t (hubR I))
    (positive : 0 < Spine.sq n) (plane : ∀ i (v : Corner), Spine.ip n (v.get (y i)) = w)
    (c : Corners D j x y) (clean : PrivateInteriors D j x)
    (motion : FiniteDrawing.Motion D rule) : I.canReverse := by
  have p := realized I S T b.modest
  obtain ⟨lo,hi,_,_⟩ := spine_bounds S.toSmall
  exact (build I S T).perturbed S T t b p.rows p.cols lo hi
    (fun i => ⟨(row_bounds I S T i).1,(row_bounds I S T i).2.1⟩)
    (fun k => ⟨(col_bounds I S T k).1,(col_bounds I S T k).2.1⟩)
    pos small u fixedL fixedR (CutBook.flat_of_plane c motion positive plane) c clean motion

#print axioms built_shift
end TriangleTree.Book.Output
