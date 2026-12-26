import SolverSmallScheme
import SolverSmallFree

noncomputable section
namespace TriangleTree.SmallTest
open Finset Bridge.Workspace Bridge.Workspace.Triangular.BoxCut
open FiniteDrawing.FiniteZero.Thom
open scoped Classical
set_option maxHeartbeats 200000

open Set Filter Topology
variable {k M N : ℕ} {c : Polar.Table} {Q : (Fin k → ℝ) → ℝ → Prop}
    {D : Scheme Q} (h : Projected 1 k M N c (locus D)) (z : Fin k → ℝ)
include h

theorem stable {x y : ℝ} (a : x ∈ Ioo 0 (safe M N c z)) (b : y ∈ Ioo 0 (safe M N c z)) :
    Q z x ↔ Q z y := by
  have co : Continuous line := continuous_pi fun _ => continuous_id
  have w := (isPreconnected_Ioo (a:=(0:ℝ)) (b:=safe M N c z)).image line co.continuousOn
  have r : ∀ v ∈ line '' Ioo 0 (safe M N c z), v ∉ frontier (locus D z) := by
    rintro _ ⟨u,m,rfl⟩
    exact free h z m
  rw [D.tests,D.tests]
  exact ⟨same w r (mem_image_of_mem _ a) (mem_image_of_mem _ b),
    same w r (mem_image_of_mem _ b) (mem_image_of_mem _ a)⟩

theorem eventually_iff {x : ℝ} (a : x ∈ Ioo 0 (safe M N c z)) :
    (∀ᶠ y in 𝓝[>] (0:ℝ), Q z y) ↔ Q z x := by
  have near : ∀ᶠ y in 𝓝[>] (0:ℝ), y ∈ Ioo 0 (safe M N c z) := Ioo_mem_nhdsGT (positive M N c z)
  constructor
  · intro e
    obtain ⟨y,b,d⟩ := (near.and e).exists
    exact (stable h z b a).mp d
  intro e
  exact near.mono fun _ b => (stable h z a b).mp e

#print axioms eventually_iff
end TriangleTree.SmallTest
