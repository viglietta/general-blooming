import SolverFanLinkColumns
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

namespace ColPlan
variable (Y : ColPlan S T a b θ g E) (u : Shift f g x y r)

include u in
theorem skew_mount (i : B I) :
    NearJoint y ((Y.bars (orderR I i)).adjust x) ((Y.fan i 0).adjust x)
      (colAxis T i) (colOrigin T i)
      (Spin.dial (colAxis T i) (r^27/2) (FreeNet.readR (home I) i))
      (window r) (toll r) := by
  have fixed := colClipped b.modest i (Y.cut i) (Y.support i) (Y.blade i 0)
    (Y.model i 0) (Y.ends i)
  have final := (Y.blade i 0).stop
  rw [colAction] at final
  obtain ⟨v,w,_,l,k⟩ := col_axis T i
  have near := (colLimits S T b.modest i).moved (s := Y.cut i) (Y.low i) (Y.high i)
  obtain ⟨p,q⟩ := trim_pins (C := colChart S T b.modest i) (s := Y.cut i)
    (colCycle S T b.modest i) fixed (Y.support i).stop final k l
    (Y.model i 0) (Y.ends i) near
  exact u.live T.toSmall (Budget.col_mount S T b i) q p (Spin.valid_dial _ _ _) fixed.origin

def shifted : Page y (rightChain (K:=I) T) .right r (orderR I)
    (colAxis T) (colOrigin T) (E.adjust x) (FreeNet.readR (home I))
    (fun i => (Y.fan i 0).adjust x) :=
  Y.trim.skew u T.toSmall Y.hub (Budget.col_support S T b)
    (Budget.col_mount S T b) (Y.skew_mount u)

def run_shift (i : B I) :
    Run (universal x y r) (r^47) (E.adjust x) ((Y.shifted u).read.blade i)
      (colChart S T b.modest i).chain (a.addrR i) :=
  (Y.shifted u).run_shift i u (colPanels b.modest i (Y.cut i) (Y.low i) (Y.high i) (Y.fan i)
    (Y.model i) (Y.blade i)) rfl (Y.labels i) T.fits ((colCount i).trans (by decide))

#print axioms skew_mount
#print axioms run_shift
end ColPlan
end TriangleTree.Crossing.Strip
