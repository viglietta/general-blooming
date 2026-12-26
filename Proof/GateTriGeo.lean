import GateTriFlat
import GateTriSupport

noncomputable section
namespace ContinuousBlooming.Drawings.Integer.Gate.Tri
open TriangleTree TriangleTree.SmallTest
open TriangleTree.Book TriangleTree.Book.Spine
open TriangleTree.Blade.Joint (starts)
open SaddleShell SaddleShell.DividerMotion SaddleShell.ActualFaces
open Set FiniteDrawing
open FanSample.Deck (vertices)
open scoped Classical
set_option maxHeartbeats 430000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

variable {α : Type} {D : Data α} {i j : α}

theorem polygon_plane (g : Drawing.Endpoints D) (i : α) : PlanarFace (polygon D i) := by
  obtain ⟨f,_,e,_,d,_⟩ := g.proper i
  change PlanarFace (convexHull ℝ (starts D i))
  rw [e]
  exact plane d

theorem polygon_compact (D : Data α) (i : α) : IsCompact (polygon D i) :=
  ((D i).finite_toSet.image _).isCompact_convexHull ℝ

theorem on_edge (g : Drawing.Endpoints D) (d : i ≠ j) :
    ProperFace (polygon D i) (polygon D i ∩ polygon D j) := by
  have cv (k : α) : Convex ℝ (polygon D k) := convex_convexHull ℝ _
  refine ⟨⟨inter_subset_left,?_⟩,(cv i).inter (cv j),?_⟩
  · intro h
    have t := Subset.trans h inter_subset_right
    apply Triangles.distinct_planes g.toGenuine d
    rw [union_eq_self_of_subset_left t]
    exact polygon_plane g j
  have k : polygon D i ∩ polygon D j = convexHull ℝ (starts D i ∩ starts D j) :=
    Subset.antisymm (g.original i j)
      (subset_inter (convexHull_mono inter_subset_left) (convexHull_mono inter_subset_right))
  change Supported _ _
  rw [k]
  obtain ⟨f,_,e,_,a,_⟩ := g.proper i
  change Supported (convexHull ℝ (starts D i)) _
  rw [e]
  exact supported a inter_subset_left

theorem common (g : Drawing.Endpoints D) (d : i ≠ j) :
    CommonFace (polygon D i) (polygon D j) := by
  refine classify (polygon_plane g i) (polygon_plane g j) (polygon_compact D i) (polygon_compact D j)
    (fun _ => Triangles.distinct_planes g.toGenuine d) ⟨on_edge g d,?_⟩
  rw [inter_comm]
  exact on_edge g d.symm

end ContinuousBlooming.Drawings.Integer.Gate.Tri

namespace ContinuousBlooming.Drawings.Integer.Gate
open TriangleTree TriangleTree.SmallTest
open TriangleTree.Blade.Joint (starts)
open SaddleShell SaddleShell.DividerMotion SaddleShell.ActualFaces
open Set FiniteDrawing

theorem geo_of_endpoints {α : Type} {D : Data α} (g : Drawing.Endpoints D) : Geo D := by
  refine ⟨Tri.polygon_plane g,?_,?_,?_,fun _ _ d => Tri.common g d,
    fun _ _ d _ => Triangles.distinct_planes g.toGenuine d,fun i j _ => g.developed i j⟩
  · intro i
    obtain ⟨_,_,e,_,d,_⟩ := g.proper i
    change HasTriangle (convexHull ℝ (starts D i))
    rw [e]
    exact Tri.spans d
  · intro i x h
    obtain ⟨_,_,e,_,d,_⟩ := g.proper i
    change x ∈ starts D i at h
    change IsCorner (convexHull ℝ (starts D i)) x
    rw [e] at h ⊢
    exact Tri.corner d h
  intro i p hp q hq
  obtain ⟨P,h⟩ := g.rigid
  rw [←h i p hp,←h i q hq,(P i).rigid]

#print axioms geo_of_endpoints
end ContinuousBlooming.Drawings.Integer.Gate
end
