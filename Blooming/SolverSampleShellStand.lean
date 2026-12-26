import SolverSampleShellShadow
import SolverSampleShellNail
import SolverFanMeshMass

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

open Deform (Gap Allowed)

namespace Gauge
variable {α : Type} [Fintype α] {K : Set (Set α)} {s t : Set α}
    {p : α → Point} {x y : Point} {g : ℝ}

theorem on_mesh (h : ∃ r ∈ K, s ⊆ r) (a : x ∈ hull p s) :
    ∃ u, Allowed K u ∧ Deform.total u = 1 ∧ Deform.place p u = x ∧ ∀ i ∉ s, u i = 0 := by
  obtain ⟨r,m,z⟩ := h
  obtain ⟨u,l,w,b,f⟩ := Deform.of_hull (K:=Set.univ) (mem_univ s) a
  exact ⟨u,⟨l.pos,r,m,fun i a => f i (fun e => a (z e))⟩,w,b,f⟩

theorem mesh_gap (e : Gap K p g) (h : ∃ r ∈ K, s ⊆ r) (k : ∃ r ∈ K, t ⊆ r)
    (a : x ∈ hull p s) (b : y ∈ hull p t) (d : Disjoint s t) :
    g ≤ dist x y := by
  obtain ⟨u,l,w,rfl,f⟩ := on_mesh h a
  obtain ⟨v,r,z,rfl,m⟩ := on_mesh k b
  refine e u v l r ?_ w z
  intro i
  by_cases c : i ∈ s
  · exact .inr (m i (disjoint_left.mp d c))
  exact .inl (f _ c)

end Gauge

namespace Template
open Casing
variable (M : Template I) (f : M.Fits μ)
    {i j : Skin I} {x y : Point} {s t : Set (Cut I)} {g : ℝ}

theorem sewn_gap (l : Gap (complex I) (M.wrap f).position g)
    (a : s ⊆ (net I).corners i) (b : t ⊆ (net I).corners j)
    (p : x ∈ hull (M.parked f) s) (q : y ∈ hull (M.parked f) t)
    (d : ∀ u ∈ s, ∀ v ∈ t, sew I u ≠ sew I v) : g ≤ dist x y := by
  have m {s : Set (Cut I)} {i : Skin I} (z : s ⊆ (net I).corners i) :
      ∃ r ∈ complex I, sew I '' s ⊆ r := by
    refine ⟨patches I i,mem_range_self i,?_⟩
    rw [patch_sew,← cut_range,← Cover.actual]
    exact image_mono z
  refine Gauge.mesh_gap l (m a) (m b) ?_ ?_ ?_
  · rw [hull,image_image]; exact p
  · rw [hull,image_image]; exact q
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨u,h,rfl⟩ ⟨v,k,e⟩
  exact d _ h _ k e.symm

theorem anchored_gap (l : Gap (complex I) (M.wrap f).position g)
    (a : s ⊆ (net I).corners i) (b : t ⊆ (net I).corners j) (d : Disjoint s t)
    (p : x ∈ hull (M.parked f) {z ∈ s | Casing.index z = 0})
    (q : y ∈ hull (M.parked f) {z ∈ t | Casing.index z = 0}) : g ≤ dist x y := by
  refine M.sewn_gap f l (i:=i) (j:=j)
    (s:={z ∈ s | Casing.index z = 0}) (t:={z ∈ t | Casing.index z = 0})
    (fun _ e => a e.1) (fun _ e => b e.1) p q ?_
  rintro (u|u) ⟨h,w⟩ (v|v) ⟨k,y⟩ g
  · have e : u = v := g
    subst v
    exact disjoint_left.mp d h k
  · exact one_ne_zero y
  · exact one_ne_zero w
  exact one_ne_zero w

#print axioms anchored_gap
end Template
end TriangleTree.Book.Jacket
