import SolverFanBallAnchors
import SolverSampleShellProvision
import SolverFanBuiltMesh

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

variable {k : ℕ} {r : ℝ}

open Growth Growth.Cover Casing Output
open TriangleTree.Blade.Joint (Corner)
open Deform (General Marks Gap mesh BoundsBall)
open Clear.Order.Layout (build realized)
open Crossing (BoardSize)
open CutBook (hubL hubR)
variable (I : SingleCut.Instance k) (S : Space r (Fintype.card (A I)))
    (T : Space r (Fintype.card (B I))) (b : BoardSize I r (bound I))
    {t μ : ℝ} (pos : 0 < t) (small : t ≤ r^140)
    (f : (actual I S T b.modest pos small).model.Fits μ)
    (a : ((actual I S T b.modest pos small).model.wrap f).Closed)
    (serial : Site I → ℕ) (e : Function.Injective serial)

include a

theorem anchored :
    (fixed I serial e).Anchored ((actual I S T b.modest pos small).model.wrap f).position := by
  let X := actual I S T b.modest pos small
  obtain ⟨l,m,n,u⟩ := X.front_axis f a
  let p := (X.model.wrap f).position
  change Deform.orient (p (axisHi I)) (p (axisLo I)) (p (eastApex I)) (p (westApex I)) ≠ 0
  unfold p
  rw [l,m,n,u]
  have h := realized I S T b.modest
  exact hub_volume (f:=X.front (hubR I)) (g:=X.front (hubL I)) I S T pos small
    (left_hub (F:=build I S T) h.rows)
    (right_hub (F:=build I S T) h.cols) ((built_proper I S T b.modest t).1 _)

#print axioms anchored
end TriangleTree.Book.Jacket.Grid
