import SolverBookHingePaid
import SolverSampleShellBilling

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

open Real
open Deform (Gap)

namespace Grid.Source
variable {r δ : ℝ} (X : Source I r δ) (f : X.model.Fits μ)

open Development

variable {R g : ℝ} (h : X.Free μ)
    (w : 1000*SaddleShell.radius μ ≤ r^200)
    (t : X.ready.Axial X.model (r^200)) (m : 0 < R) (n : 0 < g)
    (e : (X.model.wrap f).extent R) (l : Gap (Casing.complex I) (X.model.wrap f).position g)

include h w t m n e l

theorem passage (D : Reader.Diagram (net I)) :
    ∃ Q : Skin I → ℝ → Placement,
      Nonempty (Schedule (net I) (X.model.parked f) Q (μ^10) (thickness μ) (endPrice μ R g)) ∧
      (∀ u ∈ Ioc (0:ℝ) 1, Nonempty
        (Early (net I) (X.model.parked f) (fun i => Q i u) 2 (Gauge.rate μ R g) u)) ∧
      (I.canReverse → ∀ u ∈ Ioc (1:ℝ) 2,
        Distinct (net I) D.home (X.model.parked f) Q u (endPrice μ R g)) := by
  have d := X.starting h f.seam.small.1
  have a := X.model.paid_gap f d m n e l
  obtain ⟨W,b⟩ := X.itinerary f h a
  have j := X.parallel f w t
  have s := (X.stop f).clearance (X.stopping h) d a
  refine ⟨W.motion,⟨j.schedule d m n e s W⟩,fun _ z =>
    Template.Itinerary.paid_motion d m n e l W z,?_⟩
  intro y u v
  apply W.distinct d D v.1
  intro o p k a b' c d'
  have x := (Template.Track.price_le f.seam.small m n)
  linarith only [x.1,x.2.1,b y (u-1) o p k a b' c d']

theorem positive {D : Reader.Diagram (net I)}
    {A F B ε v : ℝ} {q : Casing.Cut I → Point} {p y : Skin I → Face}
    (a : Reader.Rows D (X.model.parked f) p) (b : Reader.Rows D q y)
    (Z : Budget (net I) (X.model.parked f) q p A F B ε (endPrice μ R g))
    (T : Budget.Robust (net I) (X.model.parked f) q A F B ε 2 (Gauge.rate μ R g) v) :
    (∃ η, 0 < η ∧ Gap (range (net I).corners) (landing b) η) ∧
    (I.canReverse → ∀ policy : ContactPolicy, ∀ keep : Bool,
      ExplicitFile.feasible (Output.data y (Address.terminal b.linkage y)) policy keep) := by
  obtain ⟨Q,⟨H⟩,early,mid⟩ := X.passage f h w t m n e l D
  exact ⟨H.endpoint a b Z,fun yes => H.bloom a b Z T early (mid yes)⟩

#print axioms passage
#print axioms positive
end Grid.Source
end TriangleTree.Book.Jacket
