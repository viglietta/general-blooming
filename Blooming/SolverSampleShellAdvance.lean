import SolverSampleShellMargin
import SolverBookBridgeEarly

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
open BridgeMotion (Early)
open Deform (Gap)
variable (M : Template I) (f : M.Fits μ) (d : M.Room μ)
    {u B c : ℝ}

def Speeds (B : ℝ) := ∀ u ∈ Icc (0:ℝ) 1, ∀ i x, x ∈ (net I).corners i →
  dist ((M.travel f i u).f (M.parked f x)) (M.parked f x) ≤ B*u

theorem gap_of_tests (a : M.Tests f c) (z : u ∈ Icc (0:ℝ) 1) :
    Gap (range (net I).corners) (M.letgo f u) (c*u) := by
  intro x y l r dis p q
  obtain ⟨_,⟨i,rfl⟩,h⟩ := l.localize
  obtain ⟨_,⟨j,rfl⟩,k⟩ := r.localize
  let s := {i | x i ≠ 0}
  let t := {j | y j ≠ 0}
  have a' : s ⊆ (net I).corners i := fun w g => by
    by_contra e
    exact g (h w e)
  have b' : t ⊆ (net I).corners j := fun w g => by
    by_contra e
    exact g (k w e)
  have g : Disjoint s t := Set.disjoint_left.mpr fun w l r => (dis w).elim l r
  exact a i j s t a' b' g _ z _
    (Deform.hull_of_mass l.pos (fun _ e => not_not.mp e) p) _
    (Deform.hull_of_mass r.pos (fun _ e => not_not.mp e) q)

include d

theorem release_gap : ∃ c > 0, ∀ u ∈ Icc (0:ℝ) 1,
    Gap (range (net I).corners) (M.letgo f u) (c*u) := by
  obtain ⟨c,h,a⟩ := M.all_tests f d
  exact ⟨c,h,fun _ z => M.gap_of_tests f a z⟩

theorem explicit (a : M.Speeds f B) (b : M.Tests f c) (z : u ∈ Icc (0:ℝ) 1) :
    Nonempty (Early (net I) (M.parked f) (fun i => M.travel f i u) B c u) := by
  refine ⟨Early.of_rim (drawing I) (rear I) (select I) (Cover.topology I) _
    (fun i => M.hold f i u) (fun _ _ => rfl) (a _ z) ?_⟩
  intro tag g
  have e : Development.Drive.positions (fun i => M.travel f i u) tag (M.parked f) =
      M.letgo f u := funext (fun x => (M.letgo_eq f d (g x) z).symm)
  rw [e]
  exact M.gap_of_tests f b z

theorem early : ∃ B > 0, ∃ c > 0, ∀ u ∈ Ioc (0:ℝ) 1,
    Nonempty (Early (net I) (M.parked f) (fun i => M.travel f i u) B c u) := by
  obtain ⟨B,p,h⟩ := M.bounded_speed f d
  obtain ⟨c,q,a⟩ := M.all_tests f d
  exact ⟨B,p,c,q,fun _ z => M.explicit f d h a ⟨z.1.le,z.2⟩⟩

#print axioms release_gap
#print axioms early
end Template
end TriangleTree.Book.Jacket
