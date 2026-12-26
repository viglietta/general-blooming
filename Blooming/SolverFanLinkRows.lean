import SolverFanLinkTrimmed
import SolverFanLinkRun
import SolverWingMountSpan
import SolverBookClipped
import SolverFanJointReading

noncomputable section
namespace TriangleTree.Crossing.Strip
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing Book.Attach
open Blade.Joint (Entry universal)
open Blade.Joint.Plan (Run)
open FanSample (rowTurns colTurns rowChart colChart bound rowCount colCount)
open FanSample.Clip (Interval rowPanels colPanels)
open FanSample.Deck (base vertices)
open Book.Clear (Driven rowTrim colTrim rowClipped colClipped)
open scoped Classical
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 390000

variable {ι : Type} {f g : ι → Face} {k : ℕ} {I : SingleCut.Instance k} {r θ : ℝ}
    {S : Space r (Fintype.card (A I))} {T : Space r (Fintype.card (B I))}
    {E G : Entry f} {a : Fans.Layout I ι} {b : BoardSize I r (bound I)}

structure RowPlan (S : Space r (Fintype.card (A I))) (T : Space r (Fintype.card (B I)))
    (a : Fans.Layout I ι) (b : BoardSize I r (bound I))
    (θ : ℝ) (g : ι → Face) (G : Entry f) where
  levels : Fin (Fintype.card (A I)) → Entry f
  bars : Fin (Fintype.card (A I)) → Entry f
  trim : Trimmed g (leftChain (K:=I) S) .left r levels bars
  hub : ∀ h, levels (root h) = G
  fan : ∀ i : A I, Fin (rowTurns i+1) → Entry f
  labels : ∀ i j, (fan i j).label = a.addrL i j
  cut : A I → Interval
  low : ∀ i, (cut i).l ≤ r^142
  high : ∀ i, 1-(cut i).u ≤ r^142
  model : ∀ i j, (fan i j).model = (rowTrim S T b.modest i (cut i)).chain.face j
  blade : ∀ i j, Driven S T θ (.inl (some i)) g (fan i j)
  support : ∀ i, Driven S T θ (.inl none) g (bars (orderL I i))
  ends : ∀ i, base (rowTrim S T b.modest i (cut i)) ⊆ vertices (bars (orderL I i)).model

namespace RowPlan
variable (Y : RowPlan S T a b θ g G)

def page : Page g (leftChain (K:=I) S) .left r (orderL I)
    (rowAxis S) (rowOrigin S) G (FreeNet.readL (home I)) (fun i => Y.fan i 0) :=
  Y.trim.page S.toSmall Y.hub (Budget.row_support S T b) (Budget.row_mount S T b)
    (fun i => rowClipped b.modest i (Y.cut i) (Y.support i) (Y.blade i 0)
      (Y.model i 0) (Y.ends i))

def run (i : A I) :
    Run (universal f g r) (r^47) G (Y.page.read.blade i)
      (rowChart S T b.modest i).chain (a.addrL i) :=
  Y.page.run i (rowPanels b.modest i (Y.cut i) (Y.low i) (Y.high i) (Y.fan i)
    (Y.model i) (Y.blade i)) rfl (Y.labels i) S.fits (rowCount i)

#print axioms page
#print axioms run
end RowPlan
end TriangleTree.Crossing.Strip
