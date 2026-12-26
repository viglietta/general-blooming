import SolverSampleShellFitted
import SolverSampleShellNail
import SolverSampleShellShift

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

namespace Station
variable {U V : Station μ} {s t : Set Point}

theorem carried_clear (a : IsCompact s) (b : IsCompact t)
    (l : ∀ p ∈ s, U.carries p) (r : ∀ p ∈ t, V.carries p)
    (d : ∀ p ∈ s, ∀ q ∈ t, U.leverage p = 0 → V.leverage q = 0 → p ≠ q)
    (e : Pairing U V) :
    Clearance (s ×ˢ t) (fun x u => (U.move u).f x.1) (fun x u => (V.move u).f x.2) := by
  obtain ⟨c,h,k⟩ := clearance (U:=U) (V:=V)
    (a.prod b) (U.pull_cont.comp continuous_fst) (V.pull_cont.comp continuous_snd)
    (fun _ i => l _ i.1) (fun _ i => r _ i.2) (by
      intro x m p q
      simp only [Function.comp_apply,base_pull]
      exact d _ m.1 _ m.2 p q) e.1 e.2
  refine ⟨c,h,?_⟩
  intro x m u z
  change c * u ≤ dist ((U.move u).f x.1) ((V.move u).f x.2)
  rw [pull_at (l _ m.1) z,pull_at (r _ m.2) z]
  exact k _ m _ z

theorem fixed_clear (a : IsCompact s) (b : IsCompact t)
    (d : ∀ p ∈ s, ∀ q ∈ t, p ≠ q) (g : U = V) :
    Clearance (s ×ˢ t) (fun x u => (U.move u).f x.1) (fun x u => (V.move u).f x.2) := by
  subst V
  obtain ⟨c,h,k⟩ := bounded_below (a.prod b) (continuous_fst.dist continuous_snd)
    (fun x p => dist_pos.mpr (d x.1 p.1 x.2 p.2))
  refine ⟨c/2,half_pos h,?_⟩
  intro x m u z
  exact (mul_le_of_le_one_right (half_pos h).le z.2).trans
    ((div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr ((k x m).trans
      ((closer (U.move u) x.1 x.2).trans_eq (mul_comm _ _))))

end Station

namespace Template
open Casing Quilt
variable (M : Template I) (f : M.Fits μ) (d : M.Room μ)

theorem compact_hull (s : Set (Cut I)) :
    IsCompact (hull (M.parked f) s) :=
  ((Set.toFinite s).image (M.parked f)).isCompact_convexHull ℝ

include d
theorem partial_clear {s t : Set (Cut I)} {i j : Skin I} (a : s ⊆ (net I).corners i)
    (b : t ⊆ (net I).corners j) (z : Disjoint s t) :
    Clearance (hull (M.parked f) s ×ˢ hull (M.parked f) t)
      (fun x u => (M.travel f i u).f x.1) (fun x u => (M.travel f j u).f x.2) := by
  by_cases h : Bay.ofFace i = Bay.ofFace j
  · exact Station.fixed_clear (U:=M.station f i) (V:=M.station f j)
      (M.compact_hull f s) (M.compact_hull f t)
      (fun _ p _ q => M.separate_rigid f d a b p q z h)
      (congrArg (Bay.station (M.wrap f)) h)
  exact Station.carried_clear (U:=M.station f i) (V:=M.station f j)
    (M.compact_hull f s) (M.compact_hull f t)
    (fun _ p => M.carries f d i (convexHull_mono (image_mono a) p))
    (fun _ q => M.carries f d j (convexHull_mono (image_mono b) q))
    (fun _ p _ q => M.separate_fixed f d a b p q z)
    (M.pairing f d _ _ (M.live f d i) (M.live f d j) h).1

#print axioms partial_clear
end Template
end TriangleTree.Book.Jacket
