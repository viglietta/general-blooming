import SolverBookOutputSurface
import SolverSampleLayoutPins
import SolverSampleLayoutBridge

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
set_option maxHeartbeats 170000
set_option synthInstance.maxSize 512
variable {k : ℕ} {I : SingleCut.Instance k} {r δ θ : ℝ} {z : |δ| ≤ 3}
    {S : Space r (Fintype.card (A I))} {T : Space r (Fintype.card (B I))}

open Clear.Order.Layout (PinsL PinsR bridge)
open SaddleKin (coords dot sub)

def bevelScale (o a b : SaddleKin.V) (v : ℝ) :=
  v * dot (sub o a) (sub o a) / dot (sub o a) (sub o b)

structure Closure (F : CutBook I) (S : Space r (Fintype.card (A I)))
    (T : Space r (Fintype.card (B I))) (z : |δ| ≤ 3) (e : Interval) : Prop where
  rows : PinsL S T z e F.rows F.left
  cols : PinsR S T z e F.cols F.right
  bevel : F.left (2*Fintype.card (A I)) = coords
    (trim (trim (SaddleKin.point (F.left (2*Fintype.card (A I)-1)))
      (rim I S T e.l) (1/2)) (footL I S) (1/4))
  last : F.left (2*Fintype.card (A I)+3) = coords (trim (footR I T) (topL I S) e.l)
  inside : F.right (2*Fintype.card (B I)+2) = coords
    (bridge (rim I S T e.l) (footL I S) (topR I T)
      (bevelScale (footL I S) (footR I T) (topR I T) e.l) false)
  outside : F.right (2*Fintype.card (B I)+3) = coords
    (bridge (rim I S T e.l) (footL I S) (topR I T)
      (bevelScale (footL I S) (footR I T) (topR I T) e.l) true)
end TriangleTree.Book.Output
