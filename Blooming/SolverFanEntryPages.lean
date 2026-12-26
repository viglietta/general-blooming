import SolverFanEntryBook
import SolverFanLinkRows
import SolverFanLinkColumns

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

def leftPlan (p : PinsL S T b.modest s F.rows F.left)
    (lo : s.l ≤ r^142) (hi : 1-s.u ≤ r^142)
    (small : ∀ i, (F.rows i).l ≤ r^142 ∧ 1-(F.rows i).u ≤ r^142) :
    RowPlan S T (layout I) b (first S T t) (F.stop S T b.modest)
      (F.onLeft S T b.modest t (spine .left _)) where
  levels := atLevel (F.onLeft S T b.modest t)
  bars := atBar (F.onLeft S T b.modest t)
  trim := Crossing.Strip.leftSteps p lo hi small (fun i => (F.leftName S T b.modest i).1)
    (F.leftDriven S T b.modest t)
  hub h := initial_level h
  fan i j := F.entry S T b.modest t (tag I (.inl (.inl ⟨i,j⟩)))
  labels _ _ := rfl
  cut := F.rows
  low i := (small i).1
  high i := (small i).2
  model _ _ := rfl
  blade _ _ := ⟨rfl,rfl⟩
  support i := F.leftDriven S T b.modest t (.bar (orderL I i))
  ends i := Crossing.Strip.leftBar (G := F.onLeft S T b.modest t) p
    (fun k => (F.leftName S T b.modest k).1) i

def rightPlan (p : PinsR S T b.modest s F.cols F.right)
    (lo : s.l ≤ r^142) (hi : 1-s.u ≤ r^142)
    (small : ∀ i, (F.cols i).l ≤ r^142 ∧ 1-(F.cols i).u ≤ r^142) :
    ColPlan S T (layout I) b (first S T t) (F.stop S T b.modest)
      (F.onRight S T b.modest t (spine .right _)) where
  levels := atLevel (F.onRight S T b.modest t)
  bars := atBar (F.onRight S T b.modest t)
  trim := Crossing.Strip.rightSteps p lo hi small (fun i => (F.rightName S T b.modest i).1)
    (F.rightDriven S T b.modest t)
  hub h := initial_level h
  fan i j := F.entry S T b.modest t (tag I (.inl (.inr ⟨i,j⟩)))
  labels _ _ := rfl
  cut := F.cols
  low i := (small i).1
  high i := (small i).2
  model _ _ := rfl
  blade _ _ := ⟨rfl,rfl⟩
  support i := F.rightDriven S T b.modest t (.bar (orderR I i))
  ends i := Crossing.Strip.rightBar (G := F.onRight S T b.modest t) p
    (fun k => (F.rightName S T b.modest k).1) i

#print axioms leftPlan
#print axioms rightPlan
end TriangleTree.Book.Output.CutBook
