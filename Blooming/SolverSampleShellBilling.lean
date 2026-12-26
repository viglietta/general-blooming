import SolverSampleShellRated
import SolverSampleShellPrices

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample Layout Spread
set_option maxHeartbeats 340000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512

variable {k : ℕ} {I : SingleCut.Instance k} {μ : ℝ}

open Growth Growth.Cover Output Set
open TriangleTree.Blade.Joint (Corner)
open FanSample.Deck (vertices)
set_option synthInstance.maxHeartbeats 100000

namespace Template
open Casing
open Deform (Gap)
variable (M : Template I) (f : M.Fits μ) (d : M.Room μ)
    {R g u : ℝ} (r : 0 < R) (q : 0 < g) (b : (M.wrap f).extent R)
    (l : Gap (complex I) (M.wrap f).position g)
include d r q b l

theorem paid_gap : Gap (range (net I).corners) (M.letgo f 1) (Gauge.rate μ R g) := by
  have w := M.gap_of_tests f (M.rated f d r q b l) (u:=1) ⟨zero_le_one,le_rfl⟩
  rwa [mul_one] at w

theorem paid_clearance {D : Track I} (p : Track.Powered D M f) (s : D.Spaced M μ) :
    Gap (range (net I).corners) (D.location M f) (reserveGap μ (Gauge.rate μ R g)) :=
  p.clearance s d (M.paid_gap f d r q b l)

namespace Itinerary
variable {M f} {D : Track I} (W : Itinerary M f D)

theorem paid_motion (z : u ∈ Ioc (0:ℝ) 1) :
    Nonempty (BridgeMotion.Early (net I) (M.parked f) (fun i => W.motion i u)
      2 (Gauge.rate μ R g) u) := by
  have h : u ∈ Icc (0:ℝ) 1 := ⟨z.1.le,z.2⟩
  have w : (fun i => W.motion i u) = fun i => M.travel f i u :=
    funext (fun i => W.before h i)
  rw [w]
  exact M.paid f d r q b l h

#print axioms paid_motion
#print axioms paid_clearance
end Itinerary
end Template
end TriangleTree.Book.Jacket
