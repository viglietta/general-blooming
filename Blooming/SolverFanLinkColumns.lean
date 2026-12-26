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

structure ColPlan (S : Space r (Fintype.card (A I))) (T : Space r (Fintype.card (B I)))
    (a : Fans.Layout I ι) (b : BoardSize I r (bound I))
    (θ : ℝ) (g : ι → Face) (E : Entry f) where
  levels : Fin (Fintype.card (B I)) → Entry f
  bars : Fin (Fintype.card (B I)) → Entry f
  trim : Trimmed g (rightChain (K:=I) T) .right r levels bars
  hub : ∀ h, levels (root h) = E
  fan : ∀ i : B I, Fin (colTurns i+1) → Entry f
  labels : ∀ i j, (fan i j).label = a.addrR i j
  cut : B I → Interval
  low : ∀ i, (cut i).l ≤ r^142
  high : ∀ i, 1-(cut i).u ≤ r^142
  model : ∀ i j, (fan i j).model = (colTrim S T b.modest i (cut i)).chain.face j
  blade : ∀ i j, Driven S T θ (.inr (some i)) g (fan i j)
  support : ∀ i, Driven S T θ (.inr none) g (bars (orderR I i))
  ends : ∀ i, base (colTrim S T b.modest i (cut i)) ⊆ vertices (bars (orderR I i)).model

namespace ColPlan
variable (Y : ColPlan S T a b θ g E)

def page : Page g (rightChain (K:=I) T) .right r (orderR I)
    (colAxis T) (colOrigin T) E (FreeNet.readR (home I)) (fun i => Y.fan i 0) :=
  Y.trim.page T.toSmall Y.hub (Budget.col_support S T b) (Budget.col_mount S T b)
    (fun i => colClipped b.modest i (Y.cut i) (Y.support i) (Y.blade i 0)
      (Y.model i 0) (Y.ends i))

def run (i : B I) :
    Run (universal f g r) (r^47) E (Y.page.read.blade i)
      (colChart S T b.modest i).chain (a.addrR i) :=
  Y.page.run i (colPanels b.modest i (Y.cut i) (Y.low i) (Y.high i) (Y.fan i)
    (Y.model i) (Y.blade i)) rfl (Y.labels i) T.fits ((colCount i).trans (by decide))

#print axioms page
#print axioms run
end ColPlan
end TriangleTree.Crossing.Strip
