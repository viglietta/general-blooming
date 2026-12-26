import SolverFanValenceDistinct
import SolverFanBallSelected
import SolverFanBallInitial

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell Set
open scoped Classical
set_option maxHeartbeats 340000
set_option maxRecDepth 4096

open Growth Growth.Cover Output
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample
open FanSample.Deck (vertices)
open Clear.Order.Layout (Tile)
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

open TriangleTree.Blade.Joint (Corner)
namespace Casing
variable {k : ℕ} {I : SingleCut.Instance k}

open Deform (General Gap BoundsBall mesh Marks)
open TriangleTree.Blade.Joint (starts PrivateInteriors)
open FiniteDrawing (polygon)
open Growth.Valence (noncoplanar separate)
variable {q : Site I → Point} {f : Skin I → Face} {d : ℝ}

structure CertifiedSurface (D : FiniteDrawing.Data (Skin I)) : Prop where
  body : BoundsBall (⋃ i, polygon D i)
  three : ∀ i, Growth.triangle (starts D i)
  meet : ∀ i j, polygon D i ∩ polygon D j ⊆
    convexHull ℝ (starts D i ∩ starts D j)
  distinct : Function.Injective (starts D)
  genuine : ∀ i j, i ≠ j → ∃ x ∈ starts D i, ∃ y ∈ starts D i, ∃ z ∈ starts D i,
    ∃ w ∈ starts D j, Deform.orient x y z w ≠ 0

theorem certified (M : Marks (Site I)) (gen : General q) (ball : BoundsBall (mesh (complex I) q))
    (pos : 0 < d) (gap : Gap (complex I) q d)
    (reads : ∀ i c, Corner.get c (f i) = q (siteIDs I i c))
    (g : Skin I → Face) : CertifiedSurface (Output.data f g) := by
  have s := Calibration.samples g reads
  have u (i : Skin I) : polygon (Output.data f g) i = convexHull ℝ (q '' patches I i) :=
    congrArg (convexHull ℝ) (s i)
  have l (i : Skin I) (c : Corner) :
      q (siteIDs I i c) ∈ starts (Output.data f g) i :=
    (s i).ge ⟨_,⟨c,rfl⟩,rfl⟩
  have e := gen.one_to_one M
  constructor
  · simp only [u]
    rwa [complex,Deform.mesh_union] at ball
  · intro i
    rw [s]
    obtain ⟨x,y,z,a,b,h,w⟩ := site_triangle I i
    refine ⟨q x,q y,q z,e.ne a,e.ne b,e.ne h,?_⟩
    simp [w]
  · intro i j
    rw [s,s,u,u]
    exact gap.common pos (mem_range_self i) (mem_range_self j)
  · intro i j r
    rw [s,s] at r
    apply separate I
    have w {x : Site I} (i j : Skin I)
        (h : q '' patches I i = q '' patches I j) (p : x ∈ patches I i) : x ∈ patches I j := by
      obtain ⟨y,k,r⟩ := h.le (mem_image_of_mem q p)
      exact e r ▸ k
    exact Set.Subset.antisymm (fun _ => w _ _ r) (fun _ => w _ _ r.symm)
  intro i j h
  obtain ⟨c,k⟩ := noncoplanar I gen h
  exact ⟨_,l i .apex,_,l i .lo,_,l i .hi,_,l j c,k⟩

#print axioms certified
end Casing
end TriangleTree.Book.Jacket
