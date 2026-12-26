import SolverFanEntryReversal
import SolverFanShiftRig

noncomputable section
namespace TriangleTree.Book.Output.CutBook
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample Attach
open Clear (Driven ambient first finish rowTrim colTrim)
open Clear.Order.Layout (Tile face spine PinsL PinsR)
open FanSample.Clip (Interval)
open TriangleTree.Blade.Joint (Entry Corners PrivateInteriors)
open Crossing (BoardSize)
open Crossing.Strip (RowPlan ColPlan)
open Crossing.Strip.PageFace (atLevel atBar initial_level)
open scoped Classical
set_option maxHeartbeats 380000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

variable {k : ℕ} {I : SingleCut.Instance k} {r δ : ℝ}
    (F : CutBook I) (S : Space r (Fintype.card (A I)))
    (T : Space r (Fintype.card (B I))) (w : |δ| ≤ 3) (t : ℝ)
variable (b : BoardSize I r (bound I)) {s : Interval}
    {α : Type} {D : FiniteDrawing.Data α} {j : Tag I → α}
    {rule : SaddleShell.ContactPolicy} {x y : Tag I → Face}

def hubL (I : SingleCut.Instance k) := tag I (.inr (.inl (spine .left _)))
def hubR (I : SingleCut.Instance k) := tag I (.inr (.inr (spine .right _)))

theorem perturbed (p : PinsL S T b.modest s F.rows F.left)
    (q : PinsR S T b.modest s F.cols F.right)
    (lo : s.l ≤ r^142) (hi : 1-s.u ≤ r^142)
    (rows : ∀ i, (F.rows i).l ≤ r^142 ∧ 1-(F.rows i).u ≤ r^142)
    (cols : ∀ i, (F.cols i).l ≤ r^142 ∧ 1-(F.cols i).u ≤ r^142)
    (pos : 0 < t) (small : t ≤ r^140)
    (u : TriangleTree.Blade.Joint.Shift (F.start S T b.modest t) (F.stop S T b.modest) x y r)
    (fixedL : x (hubL I) = F.start S T b.modest t (hubL I))
    (fixedR : x (hubR I) = F.start S T b.modest t (hubR I))
    (flat : ∃ w, (y (hubL I)).apex = (y (hubR I)).atPoint w)
    (c : Corners D j x y) (clean : PrivateInteriors D j x)
    (motion : FiniteDrawing.Motion D rule) : I.canReverse := by
  let L := F.onLeft S T b.modest t (spine .left _)
  let R := F.onRight S T b.modest t (spine .right _)
  have left : L.model = coverL I S T s.l s.u :=
    (F.leftName S T b.modest _).1.trans p.hub
  have right : R.model = coverR I S T s.l s.u :=
    (F.rightName S T b.modest _).1.trans q.hub
  exact Crossing.Strip.perturbed (a := layout I) (b := b) (G := L) (E := R)
    pos small s.lt (F.distinct S T b.modest t) left right
    (F.leftDriven S T b.modest t _) (F.rightDriven S T b.modest t _)
    (F.leftPlan S T t b p lo hi rows) (F.rightPlan S T t b q lo hi cols)
    (injective I) u fixedL fixedR flat c clean motion

open TriangleTree.Blade.Joint (Corner four in_shared_plane)
theorem flat_of_plane (c : Corners D j x y) (motion : FiniteDrawing.Motion D rule)
    {n : SaddleShell.Point} {d : ℝ} (positive : 0 < Spine.sq n)
    (plane : ∀ i (v : Corner), Spine.ip n (v.get (y i)) = d) :
    ∃ w, (y (hubL I)).apex = (y (hubR I)).atPoint w := by
  have e := c.lengths motion four (hubR I)
  rw [c.finish] at e
  have z : 0 < Spine.size (y (hubR I)) := by rw [e.size_eq]; exact c.proper _
  exact in_shared_plane z positive (plane _ .apex) (plane _ .lo) (plane _ .hi)
    (plane (hubL I) .apex)

#print axioms perturbed
#print axioms flat_of_plane
end TriangleTree.Book.Output.CutBook
