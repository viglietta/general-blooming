import SolverBookHingeChart
import SolverBookHingeLanding
import SolverSampleShellMeasure

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample Layout Spread
set_option maxHeartbeats 200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512

variable {k : ℕ} {I : SingleCut.Instance k} {μ : ℝ}
open Growth Growth.Cover Output Set
open BridgeMotion
set_option synthInstance.maxHeartbeats 100000

open HingeTurn Real
open TriangleTree.Blade (source source_spec source_cancel)
open Joint (endVal)
namespace Template.Track

open Landing
open Deform (Allowed Gap total place)
variable {M : Template I} {f : M.Fits μ} {D : Track I}
    {R g d : ℝ} {u : Casing.Cut I → ℝ}

theorem raw_gap (h : Gap (range (net I).corners) (D.location M f) d) :
    Gap (range (net I).corners) (D.stationPoint M f) (d/2) := by
  intro u v a b z x y
  have e := h u v a b z x y
  change _ ≤ dist (place ((M.inspect f).f ∘ D.location M f) u)
    (place ((M.inspect f).f ∘ D.location M f) v)
  rw [Development.Frame.sum _ x,Development.Frame.sum _ y]
  linarith only [e,closer (M.inspect f) (place (D.location M f) u) (place (D.location M f) v)]

variable (a : Parallel D M f) (b : M.Room μ)
include a b
theorem Parallel.all_points (p : Allowed (range (net I).corners) u) (w : total u = 1) :
    Landing.pass (M.wrap f).R (Spread.link _) (place (D.stationPoint M f) u) ∧
    place (positions (μ^10) (thickness μ) (D.stationPoint M f) 2) u =
      down μ (place (D.stationPoint M f) u) := by
  have y : covered (μ^10) (thickness μ) (range (net I).corners) (D.stationPoint M f) := by
    rintro _ ⟨i,rfl⟩
    exact ⟨level I i,a.chart b i⟩
  refine ⟨?_,(sum_motion (pow_pos f.seam.small.1 _) (Gauge.thick f.seam.small).1 y p w).2 2⟩
  obtain ⟨i,z,P,h,v,_⟩ := mass b a.links p w
  change Landing.pass _ _ (place ((M.inspect f).f ∘ D.location M f) u)
  rw [Development.Frame.sum _ w,v]
  exact a.permission h

theorem Parallel.net_gap (h : Gap (range (net I).corners) (D.location M f) d)
    (e : d ≤ 1) (l : (M.wrap f).extent R) :
    Gap (range (net I).corners)
      (positions (μ^10) (thickness μ) (D.stationPoint M f) 2) (Gauge.force μ R*d/16) := by
  intro u v x y z p q
  obtain ⟨i,s⟩ := a.all_points b x p
  obtain ⟨j,t⟩ := a.all_points b y q
  rw [s,t]
  have r : Gauge.Sized (M.wrap f).R R :=
    Casing.sized (M.closure f (M.apart f b)) l (.right none)
  exact Landing.price r (M.door_shift f) e (raw_gap h u v x y z p q) i j

omit a b in
theorem price_le (p : μ ∈ Ioo (0:ℝ) (1/100)) (r : 0 < R) (q : 0 < g) :
    0 < endPrice μ R g ∧ endPrice μ R g ≤ reserveGap μ (Gauge.rate μ R g)/2 ∧
    reserveGap μ (Gauge.rate μ R g) ≤ 1 := by
  have e := reserveGap_pos p.1 (Gauge.positive p r q)
  have m := Gauge.tiny p R
  unfold endPrice
  refine ⟨div_pos (mul_pos (Gauge.force_pos p R) e) (by norm_num),?_,?_⟩
  · linarith only [e,mul_le_mul_of_nonneg_right m e.le]
  exact min_le_of_left_le (by linarith only [(Gauge.thick p).2])

def Parallel.schedule (r : 0 < R) (q : 0 < g) (l : (M.wrap f).extent R)
    (h : Gap (range (net I).corners) (D.location M f) (reserveGap μ (Gauge.rate μ R g)))
    (W : Itinerary M f D) :
    Schedule (net I) (M.parked f) W.motion (μ^10) (thickness μ) (endPrice μ R g) := by
  obtain ⟨m,t,e⟩ := price_le f.seam.small r q
  refine W.schedule b (E:=TriangleTree.Blade.Joint.inverse (M.inspect f))
    _ m (a.chart b) (fun _ => (source_cancel _ _).symm)
    ?_ (a.net_gap b h e l)
  intro u v x y z p q
  exact t.trans (raw_gap h u v x y z p q)

#print axioms Parallel.net_gap
#print axioms Parallel.schedule
end Template.Track
end TriangleTree.Book.Jacket
