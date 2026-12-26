import SolverFanLinkRows
import SolverFanShiftPins
import SolverFanShiftPage
import SolverFanShiftRun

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
open Blade.Joint (NearJoint Shift trim_pins)
open Book.Clear (rowAction rowCycle colAction colCycle)
open FanSample.Clip (rowLimits colLimits)
open Budget (window toll)
variable {x y : ι → Face}

namespace RowPlan
variable (Y : RowPlan S T a b θ g G) (u : Shift f g x y r)

include u in
theorem skew_mount (i : A I) :
    NearJoint y ((Y.bars (orderL I i)).adjust x) ((Y.fan i 0).adjust x)
      (rowAxis S i) (rowOrigin S i)
      (Spin.dial (rowAxis S i) (r^27/2) (FreeNet.readL (home I) i))
      (window r) (toll r) := by
  have fixed := rowClipped b.modest i (Y.cut i) (Y.support i) (Y.blade i 0)
    (Y.model i 0) (Y.ends i)
  have final := (Y.blade i 0).stop
  rw [rowAction] at final
  obtain ⟨v,w,_,l,k⟩ := row_axis S i
  have near := (rowLimits S T b.modest i).moved (s := Y.cut i) (Y.low i) (Y.high i)
  obtain ⟨p,q⟩ := trim_pins (C := rowChart S T b.modest i) (s := Y.cut i)
    (rowCycle S T b.modest i) fixed (Y.support i).stop final l k
    (Y.model i 0) (Y.ends i) near
  exact u.live S.toSmall (Budget.row_mount S T b i) p q (Spin.valid_dial _ _ _) fixed.origin

def shifted : Page y (leftChain (K:=I) S) .left r (orderL I)
    (rowAxis S) (rowOrigin S) (G.adjust x) (FreeNet.readL (home I))
    (fun i => (Y.fan i 0).adjust x) :=
  Y.trim.skew u S.toSmall Y.hub (Budget.row_support S T b)
    (Budget.row_mount S T b) (Y.skew_mount u)

def run_shift (i : A I) :
    Run (universal x y r) (r^47) (G.adjust x) ((Y.shifted u).read.blade i)
      (rowChart S T b.modest i).chain (a.addrL i) :=
  (Y.shifted u).run_shift i u (rowPanels b.modest i (Y.cut i) (Y.low i) (Y.high i) (Y.fan i)
    (Y.model i) (Y.blade i)) rfl (Y.labels i) S.fits (rowCount i)

#print axioms skew_mount
#print axioms run_shift
end RowPlan
end TriangleTree.Crossing.Strip
