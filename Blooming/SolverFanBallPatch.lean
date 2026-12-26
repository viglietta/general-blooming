import SolverFanBallPosition
import SolverFanBallMass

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
variable {k : ℕ} {I : SingleCut.Instance k} {μ z : ℝ} (C : Casing I μ)

def patches (I : SingleCut.Instance k) (t : Skin I) := range (siteIDs I t)
def complex (I : SingleCut.Instance k) := range (patches I)

theorem patch_sew (I : SingleCut.Instance k) (t : Skin I) :
    patches I t = sew I '' Rim.mesh (select I) (fun i => range (faceIDs I i))
      (edgeIDs I) (bridgeIDs I) t := by
  rw [← cut_range]
  exact range_comp (sew I) (cutIDs I t)

theorem patch_image (a : C.Closed) (t : Skin I) :
    C.position '' patches I t = vertices (C.surface t) := by
  ext x
  constructor
  · rintro ⟨_,⟨c,rfl⟩,rfl⟩
    rw [C.read_surface a]
    cases c
    · exact .inl rfl
    · exact .inr (.inl rfl)
    exact .inr (.inr rfl)
  rintro (rfl|rfl|rfl)
  · exact ⟨_,⟨.apex,rfl⟩,C.read_surface a t .apex⟩
  · exact ⟨_,⟨.lo,rfl⟩,C.read_surface a t .lo⟩
  exact ⟨_,⟨.hi,rfl⟩,C.read_surface a t .hi⟩

theorem exact_mesh (a : C.Closed) :
    Deform.mesh (complex I) C.position = C.carrier := by
  rw [complex,Deform.mesh_union,← C.exact_surface,Fill.union]
  exact congrArg iUnion (funext fun t => congrArg (convexHull ℝ) (C.patch_image a t))

theorem mesh_ball (a : C.Closed) :
    Deform.BoundsBall (Deform.mesh (complex I) C.position) := by
  rw [C.exact_mesh a]
  exact C.solid a

#print axioms patch_sew
#print axioms mesh_ball
end Casing
end TriangleTree.Book.Jacket
