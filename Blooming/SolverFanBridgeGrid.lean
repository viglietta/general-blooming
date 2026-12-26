import SolverFanBridgeWriter
import SolverFanBallInverse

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
    {t μ d ε : ℝ} (pos : 0 < t) (small : t ≤ r^140)
    (f : (actual I S T b.modest pos small).model.Fits μ)
    (a : ((actual I S T b.modest pos small).model.wrap f).Closed)

open SmallTest

include a

theorem obstruction :
    Obstruction ((actual I S T b.modest pos small).model.wrap f) (r^100/2) where
  anchor := anchored I S T b pos small f a SerialTag.tag SerialTag.inj
  inverse := by
    intro u v p g l w y h rule
    exact inverse (rule:=rule) I S T b pos small f a SerialTag.tag SerialTag.inj
      p g l w h

#print axioms obstruction
end TriangleTree.Book.Jacket.Grid
