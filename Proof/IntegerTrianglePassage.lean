import IntegerTriangleRoute
noncomputable section
namespace TriangleTree.Book.Jacket.Repaired
open Set Relation Growth Growth.Cover Output Casing
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample
open Clear.Order.Layout (Tile)
open Blade.Joint (Corner)
open SaddleShell SaddleMount.TrianglePair.Flip
open TriangleTree.Deform
open scoped Classical
set_option maxHeartbeats 390000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
open Development Development.Reader BridgeMotion
open Real

variable {k : ℕ} {I : SingleCut.Instance k} {μ : ℝ} {r δ : ℝ}
    (X : Grid.Source I r δ) (f : X.model.Fits μ)

theorem passage {R g : ℝ} (h : X.Free μ)
    (w : 1000*SaddleShell.radius μ ≤ r^200)
    (t : X.ready.Axial X.model (r^200)) (m : 0 < R) (n : 0 < g)
    (e : (X.model.wrap f).extent R)
    (l : Gap (Casing.complex I) (X.model.wrap f).position g) :
    Nonempty (Repaired.Route (X.model.wrap f) 2 (Gauge.rate μ R g / rateDiv I R g)
      (endPrice μ R g / rateDiv I R g)) := by
  have d := X.starting h f.seam.small.1
  have a := X.model.paid_gap f d m n e l
  obtain ⟨W,b⟩ := X.itinerary f h a
  have j := X.parallel f w t
  have s := (X.stop f).clearance (X.stopping h) d a
  have z := X.model.closure f (X.model.apart f d)
  have blocks : SharedMotion I W.motion := by
    intro u p i
    rfl
  have hold : SameCorners (X.model.wrap f) W.motion := by
    intro u i j x hx hy
    exact W.holds d u hx hy
  refine route blocks hold (Address.chart I) z m n e l (j.schedule d m n e s W)
    (fun _ _ => rfl) (Gauge.positive f.seam.small m n)
    (fun _ y => Template.Itinerary.paid_motion d m n e l W y) ?_
  intro y u v
  apply W.distinct d (Address.chart I) v.1
  intro o p k a c h' d'
  have x := (Template.Track.price_le f.seam.small m n)
  linarith only [x.1,x.2.1,b y (u-1) o p k a c h' d']

variable {C : Casing I μ} {M c d : ℝ}
    {q : Casing.Site I → Point}
    (b : Reader.Rows (disk I) (q ∘ Casing.sew I) (triangles I q))

theorem positive (a : C.Closed) (R : Repaired.Route C M c d)
    {A D B ε v : ℝ}
    (z : Budget (repairedNet I) (C.position ∘ Casing.sew I)
      (q ∘ Casing.sew I) (triangles I C.position) A D B ε d)
    (t : Budget.Robust (repairedNet I) (C.position ∘ Casing.sew I)
      (q ∘ Casing.sew I) A D B ε M c v) :
    (∃ η, 0 < η ∧ Gap (range (repairedNet I).corners) (landing b) η) ∧
    (I.canReverse → ∀ policy : ContactPolicy, ∀ keep : Bool,
      ExplicitFile.feasible (Output.data (triangles I q) (Address.terminal b.linkage (triangles I q)))
        policy keep) := by
  have u := nominal_rows I C a
  exact ⟨R.schedule.endpoint u b z,fun yes =>
    R.schedule.bloom u b z t R.early (R.middle yes)⟩

#print axioms passage
#print axioms positive
end TriangleTree.Book.Jacket.Repaired
end
