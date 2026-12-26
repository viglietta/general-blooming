import StripArchiveValid
import SolverDeformBall

noncomputable section
namespace PairedInteger.Strip.Topology
open FiniteDrawing TriangleTree
open ContinuousBlooming.Drawings.Integer (File)
open ContinuousBlooming.Drawings.Integer.Triangles (solid)
open scoped Classical
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

theorem Certified.ball {f : File} (h : Certified f) :
    Deform.BoundsBall (⋃ i, polygon (solid f) i) := by
  obtain ⟨_,_,_,_,S,X,U,e,g,_,image,_⟩ := h.realization
  have eq : (⋃ i, polygon (solid f) i) = U.f '' S.skin := by
    rw [← g.boundary,Set.image_iUnion]
    ext p
    rw [Set.mem_iUnion,Set.mem_iUnion]
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨e i,image i ▸ hi⟩
    rintro ⟨j,hj⟩
    exact ⟨e.symm j,by rw [image,e.apply_symm_apply];exact hj⟩
  rw [eq]
  exact Deform.BoundsBall.map ⟨S.solid,g.ball⟩ U.f

#print axioms Certified.ball
end PairedInteger.Strip.Topology
end
