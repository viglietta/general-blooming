import SolverSampleShellMeasure
import SolverSampleShellAdvance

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

open TriangleTree.Blade.Joint.Error (Close)
open Quilt (hull)

namespace Template
open Casing
variable (M : Template I) (f : M.Fits μ) (d : M.Room μ)
    {R g u : ℝ} {s t : Set (Cut I)} {i j : Skin I} {P Q : Point}
    (r : 0 < R) (q : 0 < g) (b : (M.wrap f).extent R)
    (l : Deform.Gap (complex I) (M.wrap f).position g)
include d r q b l

theorem rate_at (z : u ∈ Icc (0:ℝ) 1)
    (a : s ⊆ (net I).corners i) (c : t ⊆ (net I).corners j)
    (h : Disjoint s t) (x : P ∈ hull (M.parked f) s) (y : Q ∈ hull (M.parked f) t) :
    Gauge.rate μ R g * u ≤ dist ((M.travel f i u).f P) ((M.travel f j u).f Q) := by
  by_cases e : Bay.ofFace i = Bay.ofFace j
  · have v := M.sewn_gap f l a c x y (fun _ m _ n w =>
      Set.disjoint_left.mp h m ((common_station (a m) (c n) e w).symm ▸ n))
    have w : M.travel f i = M.travel f j :=
      congrArg (fun t => (Bay.station (M.wrap f) t).move) e
    rw [w]
    exact (Gauge.short f.L.small r q z).trans ((div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      (v.trans ((closer (M.travel f j u) P Q).trans_eq (mul_comm _ _))))
  have laws := M.pairing f d _ _ (M.live f d i) (M.live f d j) e
  have p := M.carries f d i (convexHull_mono (image_mono a) x)
  have t' := M.carries f d j (convexHull_mono (image_mono c) y)
  rcases le_or_gt (Gauge.arm R g) ((M.station f i).leverage P) with w|w
  · exact M.long_arm f d b z laws.2.1 p t' w
  rcases le_or_gt (Gauge.arm R g) ((M.station f j).leverage Q) with m|m
  · rw [dist_comm]
    exact M.long_arm f d b z laws.2.2 t' p m
  obtain ⟨X,hx,k⟩ := M.small_arm f d r q b z a x w
  obtain ⟨Y,hy,n⟩ := M.small_arm f d r q b z c y m
  exact Gauge.anchored f.L.small r q z k n (M.anchored_gap f l a c h hx hy)

theorem rated : M.Tests f (Gauge.rate μ R g) := by
  intro i j s t a c h u z P x Q y
  rw [M.released f d a z] at x
  rw [M.released f d c z] at y
  obtain ⟨P,p,rfl⟩ := x
  obtain ⟨Q,w,rfl⟩ := y
  exact M.rate_at f d r q b l z a c h p w

theorem paid (z : u ∈ Icc (0:ℝ) 1) :
    Nonempty (BridgeMotion.Early (net I) (M.parked f) (fun i => M.travel f i u)
      2 (Gauge.rate μ R g) u) :=
  M.explicit f d (M.two f d) (M.rated f d r q b l) z

#print axioms paid
end Template
end TriangleTree.Book.Jacket
