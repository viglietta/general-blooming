import IntegerTriangleApex
import SolverFanBuiltMesh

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

theorem perturbedApex (p : PinsL S T b.modest s F.rows F.left)
    (q : PinsR S T b.modest s F.cols F.right)
    (lo : s.l ≤ r^142) (hi : 1-s.u ≤ r^142)
    (rows : ∀ i, (F.rows i).l ≤ r^142 ∧ 1-(F.rows i).u ≤ r^142)
    (cols : ∀ i, (F.cols i).l ≤ r^142 ∧ 1-(F.cols i).u ≤ r^142)
    (pos : 0 < t) (small : t ≤ r^140)
    (u : TriangleTree.Blade.Joint.Shift (F.start S T b.modest t) (F.stop S T b.modest) x y r)
    (P : Crossing.HubPair r (footL I S) (footR I T)) {l' h' : ℝ} (lt' : l' < h')
    (fixedL : ((F.onLeft S T b.modest t (spine .left _)).adjust x).model = P.left l' h')
    (fixedR : ((F.onRight S T b.modest t (spine .right _)).adjust x).model = P.right l' h')
    (flat : ∃ w, (y (hubL I)).apex = (y (hubR I)).atPoint w)
    (c : Corners D j x y) (clean : PrivateInteriors D j x)
    (motion : FiniteDrawing.Motion D rule) : I.canReverse := by
  let L := F.onLeft S T b.modest t (spine .left _)
  let R := F.onRight S T b.modest t (spine .right _)
  have left : L.model = coverL I S T s.l s.u :=
    (F.leftName S T b.modest _).1.trans p.hub
  have right : R.model = coverR I S T s.l s.u :=
    (F.rightName S T b.modest _).1.trans q.hub
  exact Crossing.Strip.perturbedApex (a := layout I) (b := b) (G := L) (E := R)
    pos small s.lt (F.distinct S T b.modest t) left right
    (F.leftDriven S T b.modest t _) (F.rightDriven S T b.modest t _)
    (F.leftPlan S T t b p lo hi rows) (F.rightPlan S T t b q lo hi cols)
    (injective I) u P lt' fixedL fixedR flat c clean motion

open TriangleTree.Blade.Joint (Corner four in_shared_plane)
end TriangleTree.Book.Output.CutBook
end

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

theorem positioned_shift (pos : 0 < t) (small : t ≤ r^140)
    (u : Shift ((build I S T).start S T b.modest t) ((build I S T).stop S T b.modest) x y r)
    (P : Crossing.HubPair r (footL I S) (footR I T)) {l' h' : ℝ} (lt' : l' < h')
    (fixedL : (((build I S T).onLeft S T b.modest t (spine .left _)).adjust x).model = P.left l' h')
    (fixedR : (((build I S T).onRight S T b.modest t (spine .right _)).adjust x).model = P.right l' h')
    (positive : 0 < Spine.sq n) (plane : ∀ i (v : Corner), Spine.ip n (v.get (y i)) = w)
    (c : Corners D j x y) (clean : PrivateInteriors D j x)
    (motion : FiniteDrawing.Motion D rule) : I.canReverse := by
  have p := realized I S T b.modest
  obtain ⟨lo,hi,_,_⟩ := spine_bounds S.toSmall
  exact (build I S T).perturbedApex S T t b p.rows p.cols lo hi
    (fun i => ⟨(row_bounds I S T i).1,(row_bounds I S T i).2.1⟩)
    (fun k => ⟨(col_bounds I S T k).1,(col_bounds I S T k).2.1⟩)
    pos small u P lt' fixedL fixedR (CutBook.flat_of_plane c motion positive plane) c clean motion

open TriangleTree.Deform (Marks Selected Gap General mesh BoundsBall)

theorem shifted_mesh {γ : Type} [Fintype γ] {K : Set (Set γ)}
    {p q : γ → SaddleShell.Point} {d : ℝ} (M : Marks γ)
    (pos : 0 < t) (small : t ≤ r^140)
    (hd : 0 < d) (g : Gap K p d) (ball : BoundsBall (mesh K p))
    (near : ∀ i, dist (q i) (p i) ≤ min (r^100/2) (d/4))
    (general : General q)
    (H : Selected K p q ((build I S T).start S T b.modest t)
      ((build I S T).stop S T b.modest) x y D j)
    (P : Crossing.HubPair r (footL I S) (footR I T)) {l' h' : ℝ} (lt' : l' < h')
    (fixedL : (((build I S T).onLeft S T b.modest t (spine .left _)).adjust x).model = P.left l' h')
    (fixedR : (((build I S T).onRight S T b.modest t (spine .right _)).adjust x).model = P.right l' h')
    (positive : 0 < Spine.sq n) (plane : ∀ i (v : Corner), Spine.ip n (v.get (y i)) = w) :
    BoundsBall (mesh K q) ∧ Gap K q (d/2) ∧
      (FiniteDrawing.Motion D rule → I.canReverse) := by
  have e (i : γ) : dist (q i) (p i) ≤ d/4 := (near i).trans (min_le_right _ _)
  have l := g.survives e
  have c := H.private_mesh M l (half_pos hd) general
  exact ⟨g.ball e ball,l,positioned_shift I S T b pos small
    (H.shift fun i => (near i).trans (min_le_left _ _))
    P lt' fixedL fixedR positive plane c.1 c.2⟩

#print axioms shifted_mesh
end TriangleTree.Book.Output

end
