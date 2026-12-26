import SolverBookHingeDrive
import SolverBookHingeGap
import SolverBookRoute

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

def ready := X.track (Clear.finish X.S X.T) π

def Free (μ : ℝ) : Prop :=
  ∀ v θ, Clear.Stage X.S X.T v → X.φ ≤ θ → θ ≤ π →
    (θ = X.φ ∨ v = Clear.finish X.S X.T) → (X.track v θ).Spaced X.model μ

theorem le_pi : X.φ ≤ π := by linarith only [X.acute,pi_pos]

theorem starting (h : X.Free μ) (p : 0 < μ) : X.model.Room μ := by
  obtain ⟨U⟩ := Clear.compact_route X.S X.T
  have e := h _ X.φ (U.stage _ U.start) le_rfl X.le_pi (.inl rfl)
  rw [X.track_start] at e
  exact Template.Track.room X.model e p

theorem stopping (h : X.Free μ) : X.ready.Spaced X.model μ := by
  obtain ⟨U⟩ := Clear.compact_route X.S X.T
  exact h _ π (U.stage _ U.stop) X.le_pi le_rfl (.inr rfl)

theorem finish_stage : Clear.Stage X.S X.T (Clear.finish X.S X.T) := by
  obtain ⟨U⟩ := Clear.compact_route X.S X.T
  exact U.stage _ U.stop

def stop : Template.Track.Powered X.ready X.model f :=
  X.drive f _ _ X.finish_stage X.le_pi le_rfl (.inr rfl)

def ghost : Template.Itinerary X.model f X.ready where
  state u := X.track
    (fun i => (1-u)*Front.dial r (home I) i + u*Clear.finish X.S X.T i)
    ((1-u)*X.φ + u*π)
  smooth := X.smooth (v:=fun u i =>
      (1-u)*Front.dial r (home I) i + u*Clear.finish X.S X.T i)
    (a:=fun u => (1-u)*X.φ + u*π) (by intro i; fun_prop) (by fun_prop)
  first := by simpa using X.track_start
  ends := by simp [ready]
  bonded u := X.bonded f _ _

def choice {U : Clear.Route X.S X.T} (F : U.Flight X.φ) :
    Template.Itinerary X.model f X.ready where
  state u := X.track (F.dialAt u) (F.aperture u)
  smooth := X.smooth (v:=F.dialAt) (a:=F.aperture)
    (fun i => (continuous_apply i).comp F.cont) F.swing
  first := by rw [F.start,F.first,X.track_start]
  ends := by rw [F.stop,F.last]; rfl
  bonded u := X.bonded f _ _

theorem itinerary {c : ℝ} (h : X.Free μ)
    (l : Gap (range (net I).corners) (X.model.letgo f 1) c) :
    ∃ R : Template.Itinerary X.model f X.ready, I.canReverse → ∀ u : ℝ,
      Gap (range (net I).corners) ((R.state u).location X.model f) (reserveGap μ c) := by
  by_cases y : I.canReverse
  · obtain ⟨U⟩ := Clear.compact_route X.S X.T
    obtain ⟨F⟩ := U.flight y X.le_pi
    refine ⟨X.choice f F,?_⟩
    intro _ u
    have m := U.stage _ (F.mem u)
    have a := F.bound u
    have p := X.drive f _ _ m a.1 a.2 (F.order u)
    exact p.clearance (h _ _ m a.1 a.2 (F.order u))
      (X.starting h f.seam.small.1) l
  exact ⟨X.ghost f,fun t => (y t).elim⟩

#print axioms starting
#print axioms itinerary
end Grid.Source
end TriangleTree.Book.Jacket
