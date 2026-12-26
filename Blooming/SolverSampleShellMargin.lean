import SolverSampleShellPartial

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
open Casing Quilt
variable (M : Template I) (f : M.Fits μ) (d : M.Room μ)
    {i j : Skin I} {s t : Set (Cut I)} {u : ℝ}

include d in
theorem released (a : s ⊆ (net I).corners i) (z : u ∈ Icc (0:ℝ) 1) :
    hull (M.letgo f u) s = (M.travel f i u).f '' hull (M.parked f) s := by
  have b : Fill.Blend (M.travel f i u).f := by
    intro v w e x y
    rw [show v = 1-w by linarith only [e]]
    exact (M.travel f i u).affine x y w
  rw [hull,hull,b.hull,image_image]
  exact congrArg (convexHull ℝ) (Set.image_congr (fun _ k => M.letgo_eq f d (a k) z))

def Test (s t : Set (Cut I)) (c : ℝ) :=
  ∀ u ∈ Icc (0:ℝ) 1, ∀ x ∈ hull (M.letgo f u) s,
    ∀ y ∈ hull (M.letgo f u) t, c*u ≤ dist x y

def Tests (c : ℝ) :=
  ∀ (i j : Skin I) (s t : Set (Cut I)), s ⊆ (net I).corners i →
    t ⊆ (net I).corners j → Disjoint s t → M.Test f s t c

include d in
theorem one_test (a : s ⊆ (net I).corners i) (b : t ⊆ (net I).corners j)
    (h : Disjoint s t) : ∃ c > 0, M.Test f s t c := by
  obtain ⟨c,p,l⟩ := M.partial_clear f d a b h
  refine ⟨c,p,?_⟩
  intro u z x m y n
  rw [M.released f d a z] at m
  rw [M.released f d b z] at n
  obtain ⟨x,r,rfl⟩ := m
  obtain ⟨y,q,rfl⟩ := n
  exact l (x,y) ⟨r,q⟩ _ z

open Filter Topology

include d in
theorem all_tests : ∃ c > 0, M.Tests f c := by
  have e : ∀ᶠ c : ℝ in 𝓝 0, M.Tests f c := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_all.mpr fun s => eventually_all.mpr fun t => ?_
    by_cases h : s ⊆ (net I).corners i ∧ t ⊆ (net I).corners j ∧ Disjoint s t
    · obtain ⟨c,p,l⟩ := M.one_test f d h.1 h.2.1 h.2.2
      filter_upwards [gt_mem_nhds p] with m v
      intro _ _ _ u z x a y b
      exact (mul_le_mul_of_nonneg_right v.le z.1).trans (l _ z _ a _ b)
    exact Eventually.of_forall fun _ a b z => (h ⟨a,b,z⟩).elim
  have g : ∀ᶠ c : ℝ in 𝓝[>] 0, M.Tests f c := e.filter_mono nhdsWithin_le_nhds
  exact (eventually_mem_nhdsWithin.and g).exists

#print axioms all_tests
end Template
end TriangleTree.Book.Jacket
