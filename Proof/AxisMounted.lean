import IntegerTriangleMesh
import AxisSelection
import IntegerTriangleDistinct

noncomputable section
namespace TriangleTree.Book.Jacket.Repaired
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FanSample Attach Comparisons Comparisons.Wing
open Clear.Order.Layout (build realized spine)
open Growth Growth.Cover Output Casing CutBook
open SaddleShell (Point)
open SaddleKin (coords)
open scoped Classical
set_option maxHeartbeats 520000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {k : ℕ} (I : SingleCut.Instance k)


open TriangleTree.Deform
open Blade.Joint (Corner unplace_transport)
open Crossing (transport HubPair)
open Clear (ambient first finish)

variable {r t : ℝ} (S : Space r (Fintype.card (A I))) (T : Space r (Fintype.card (B I)))
    (b : Crossing.BoardSize I r (bound I))

theorem read_motion {γ β : Type} [Fintype γ] {K : Set (Set γ)}
    {p q : γ → Point} {d : ℝ} (M : Marks γ) {D : FiniteDrawing.Data β}
    {j : Tag I → β} {x y : Tag I → Face} {n : Point} {w : ℝ}
    (pos : 0 < t) (small : t ≤ r^140)
    (hd : 0 < d) (g : Gap K p d) (ball : BoundsBall (mesh K p))
    (near : ∀ i, dist (q i) (p i) ≤ min (r^100/2) (d/4))
    (general : General q)
    (H : Selected K p q ((build I S T).start S T b.modest t)
      ((build I S T).stop S T b.modest) x y D j)
    (P : HubPair r (footL I S) (footR I T)) {l u : ℝ} (lt : l < u)
    (L : x (hubL I) = transport (Clear.ambient S T (Front.dial r (home I)) (Clear.first S T t) (.inl none))
      (P.left l u))
    (R : x (hubR I) = transport (Clear.ambient S T (Front.dial r (home I)) (Clear.first S T t) (.inr none))
      (P.right l u))
    (positive : 0 < Spine.sq n) (plane : ∀ i (v : Corner), Spine.ip n (v.get (y i)) = w)
    (rule : SaddleShell.ContactPolicy) (motion : FiniteDrawing.Motion D rule) : I.canReverse := by
  let F := build I S T
  let G := F.onLeft S T b.modest t (Clear.Order.Layout.spine .left _)
  let E := F.onRight S T b.modest t (Clear.Order.Layout.spine .right _)
  have m : (G.adjust x).model = P.left l u := by
    change Blade.unplace G.start (x (hubL I)) = _
    rw [L]
    have e := (F.leftDriven S T b.modest t (Clear.Order.Layout.spine .left _)).start
    rw [show G.start = _ from e, unplace_transport]
  have m' : (E.adjust x).model = P.right l u := by
    change Blade.unplace E.start (x (hubR I)) = _
    rw [R]
    have e := (F.rightDriven S T b.modest t (Clear.Order.Layout.spine .right _)).start
    rw [show E.start = _ from e, unplace_transport]
  exact (shifted_mesh I S T b (rule:=rule) M pos small hd g ball near general H
    P lt m m' positive plane).2.2 motion

#print axioms read_motion
end TriangleTree.Book.Jacket.Repaired
end
