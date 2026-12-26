import IntegerTriangleDistinct
import SolverSampleShellAudit
noncomputable section
namespace TriangleTree.Book.Jacket.Repaired
open Set Relation Growth Growth.Cover Output Casing
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample
open Clear.Order.Layout (Tile)
open Blade.Joint (Corner)
open SaddleShell SaddleMount.TrianglePair.Flip
open TriangleTree.Deform
open scoped Classical
set_option maxHeartbeats 390000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
open Development Development.Reader
open TriangleTree.Blade.Joint (starts)
open FiniteDrawing (polygon)
open TriangleTree.SmallTest.Drawing (start_vertices)

variable {k : ℕ} (I : SingleCut.Instance k)

theorem no_third : (repairedNet I).Unbranched := by
  have a : Valence.boundary (ids I) (u I) (bridgeIDs I) = Valence.inventory I := by
    funext r
    rcases r with _|(_|p)
    · rfl
    · rfl
    change range (u I p) = range (edgeIDs I p)
    ext x
    constructor
    · rintro ⟨b,rfl⟩
      exact ⟨_,rfl⟩
    rintro ⟨b,rfl⟩
    exact ⟨_,congrArg (edgeIDs I p) (twice (switchSide I p) b)⟩
  have z : Valence.Clean (Valence.boundary (ids I) (u I) (bridgeIDs I)) := by
    rw [a]
    exact Valence.complete I
  have t : Valence.Clean (patch I).corners := Valence.clean z (select I)
  have m {x i} (h : x ∈ (repairedNet I).corners i) : reverseCut I x ∈ (patch I).corners i := by
    change x ∈ range (labels I i) at h
    rw [corner_image] at h
    obtain ⟨y,w,rfl⟩ := h
    rwa [reverse_twice]
  intro i j l x y e p q r s n
  exact (t _ _ ((reverse_twice I).injective.ne e) i j l
    ⟨m p.1,m q.1⟩ ⟨m p.2,m q.2⟩ ⟨m r,m s⟩).resolve_left n

variable {q : Casing.Site I → Point} {g : Skin I → Face} {d : ℝ}

theorem material_names (i : Skin I) :
    starts (Output.data (triangles I q) g) i = q '' faceSet I i := by
  rw [start_vertices]
  ext x
  constructor
  · rintro (rfl|rfl|rfl)
    · exact ⟨_,⟨.apex,rfl⟩,rfl⟩
    · exact ⟨_,⟨.lo,rfl⟩,rfl⟩
    exact ⟨_,⟨.hi,rfl⟩,rfl⟩
  rintro ⟨_,⟨c,rfl⟩,rfl⟩
  cases c
  · exact .inl rfl
  · exact .inr (.inl rfl)
  exact .inr (.inr rfl)

theorem different_planes (gen : General q) {i j : Skin I} (e : i ≠ j) :
    ∃ c, Deform.orient (q (sewn I i .apex)) (q (sewn I i .lo))
      (q (sewn I i .hi)) (q (sewn I j c)) ≠ 0 := by
  have z : ¬ faceSet I j ⊆ faceSet I i := fun m =>
    e (faces_injective I ((sewn_triangle I j).full (sewn_triangle I i) m).symm)
  obtain ⟨_,⟨c,rfl⟩,w⟩ := not_subset.mp z
  have d (u : Corner) : sewn I j c ≠ sewn I i u := fun h => w ⟨u,h.symm⟩
  have l := sewn_injective I i
  exact ⟨c,gen (sewn I i .apex,sewn I i .lo,sewn I i .hi,sewn I j c)
    ⟨l.ne (by intro e; cases e),l.ne (by intro e; cases e),d .apex,
      l.ne (by intro e; cases e),d .lo,d .hi⟩⟩

theorem physical_surface (gen : General q) (ball : BoundsBall (mesh (Repaired.complex I) q))
    (pos : 0 < d) (gap : Gap (Repaired.complex I) q d)
    (g : Skin I → Face) : Casing.CertifiedSurface (Output.data (triangles I q) g) := by
  let F := Output.data (triangles I q) g
  have s (i) : starts F i = q '' faceSet I i := material_names I i
  have v (i) : polygon F i = convexHull ℝ (q '' faceSet I i) := congrArg (convexHull ℝ) (s i)
  have l (i : Skin I) (c : Corner) : q (sewn I i c) ∈ starts F i :=
    (s i).ge ⟨_,⟨c,rfl⟩,rfl⟩
  have e := gen.one_to_one (markers I)
  change Casing.CertifiedSurface F
  constructor
  · simp only [v]
    rwa [Repaired.complex,Deform.mesh_union] at ball
  · intro i
    rw [s]
    obtain ⟨x,y,z,a,b,h,w⟩ := sewn_triangle I i
    refine ⟨q x,q y,q z,e.ne a,e.ne b,e.ne h,?_⟩
    simp [w]
  · intro i j
    rw [s,s,v,v]
    exact gap.common pos (mem_range_self i) (mem_range_self j)
  · intro i j h
    rw [s,s] at h
    exact faces_injective I (Set.image_injective.mpr e h)
  intro i j h
  obtain ⟨c,k⟩ := different_planes I gen h
  exact ⟨_,l i .apex,_,l i .lo,_,l i .hi,_,l j c,k⟩

#print axioms no_third
#print axioms physical_surface
end TriangleTree.Book.Jacket.Repaired
end
