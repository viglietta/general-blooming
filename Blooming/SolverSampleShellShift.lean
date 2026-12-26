import SolverSampleShellNeedle
import SolverSampleShellDuel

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
variable (M : Template I) (f : M.Fits μ) (d : M.Room μ)
    {i : Skin I} {x : Cut I} {u : ℝ}
include d

theorem carries_vertex (h : x ∈ (net I).corners i) :
    (M.station f i).carries (M.parked f x) :=
  M.carries f d i (subset_convexHull ℝ _ (mem_image_of_mem _ h))

theorem live (i : Skin I) : Station.Live (M.station f i) := by
  have h : cutIDs I i .lo ∈ (net I).corners i :=
    (Cover.actual I i).symm.subset ⟨.lo,rfl⟩
  exact ⟨_,M.carries_vertex f d h⟩

theorem travel_start (i : Skin I) (p : Point) : (M.travel f i 0).f p = p := by
  obtain ⟨_,m⟩ := M.live f d i
  exact Part.initial m (M.station f i).M.F.small.1 (M.station f i).M.E (thickness μ) p

theorem travel_cont (i : Skin I) (p : Point) :
    Continuous (fun u => (M.travel f i u).f p) := by
  obtain ⟨_,m⟩ := M.live f d i
  exact Part.cont m (M.station f i).M.F.small.1 (M.station f i).M.E (thickness μ) p

theorem letgo_eq (h : x ∈ (net I).corners i) (a : u ∈ Icc (0:ℝ) 1) :
    M.letgo f u x = (M.travel f i u).f (M.parked f x) := by
  rcases x with v|⟨p,b⟩
  · have e : (M.station f i).leverage (M.parked f (.inl v)) = 0 := M.latch f d h
    exact (Station.still e (M.carries_vertex f d h) a).symm
  obtain ⟨j,rfl⟩ := extra_owner h
  rfl

def speed (i : Skin I) := price (M.station f i).M.K (thickness μ) (M.station f i).tag

theorem speed_bound (h : x ∈ (net I).corners i) (a : u ∈ Icc (0:ℝ) 1) :
    dist ((M.travel f i u).f (M.parked f x)) (M.parked f x) ≤ M.speed f i*u :=
  Station.step_price (M.carries_vertex f d h) a

theorem bounded_speed : ∃ B > 0, ∀ u ∈ Icc (0:ℝ) 1, ∀ i x, x ∈ (net I).corners i →
    dist ((M.travel f i u).f (M.parked f x)) (M.parked f x) ≤ B*u := by
  obtain ⟨b,e⟩ := (Set.finite_range (M.speed f)).bddAbove
  exact ⟨max 1 b,one_pos.trans_le (le_max_left _ _),fun _ h i _ z =>
    (M.speed_bound f d z h).trans (mul_le_mul_of_nonneg_right
      ((e (mem_range_self i)).trans (le_max_right _ _)) h.1)⟩

#print axioms letgo_eq
#print axioms travel_start
#print axioms bounded_speed
end Template
end TriangleTree.Book.Jacket
