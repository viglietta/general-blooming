import SolverFanShiftFrame
import SolverFanJointHubPlan

noncomputable section
namespace TriangleTree.Crossing
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing Book.Attach Balance.Zigzag
open Book.Attach.Backbone (direction moment)
open SaddleKin (V coords)
open Blade.Joint (Corners Entry World Shared)
open FanSample (bound rowChart colChart)
open scoped Classical
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

variable {ι α : Type} {f g : ι → Face} {D : FiniteDrawing.Data α}
    {rule : SaddleShell.ContactPolicy} {j : ι → α}
    {k : ℕ} {I : SingleCut.Instance k} {r : ℝ}
    {S : Space r (Fintype.card (A I))} {T : Space r (Fintype.card (B I))}
    {E G : Entry f} {l h : ℝ}

open Blade.Joint (Shift Corner)
variable {x y : ι → Face}
namespace HubPlan
variable (u : HubPlan I S T g E G l h)

include u in
theorem start_lo : (f E.label).lo = (f G.label).lo := by
  rw [← E.home,← G.home,u.right,u.left]
  exact u.rim_match l

include u in
theorem start_hi : (f E.label).hi = (f G.label).hi := by
  rw [← E.home,← G.home,u.right,u.left]
  exact u.rim_match h

def adjusted (s : Shift f g x y r)
    (right : x E.label = f E.label) (left : x G.label = f G.label) :
    HubPlan I S T y (E.adjust x) (G.adjust x) l h where
  left := (Blade.Joint.Entry.unchanged (e := G) left).trans u.left
  right := (Blade.Joint.Entry.unchanged (e := E) right).trans u.right
  distinct := u.distinct
  start := u.start
  valid := u.valid
  near := u.near
  lower := u.lower
  upper := u.upper
  order := u.order
  lo := (s.retains E.label G.label .lo .lo u.start_lo u.lo).2
  hi := (s.retains E.label G.label .hi .hi u.start_hi u.hi).2
  initial := u.initial

#print axioms adjusted
end HubPlan
end TriangleTree.Crossing
