import SolverFanBallJoin

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell Set
open scoped Classical
set_option maxHeartbeats 340000
set_option maxRecDepth 4096

namespace Joined
variable {A B : PageMap} (h : Joined A B)
open Fold (outer half)

theorem lifted (d : Bool) (T : Set Point) :
    piece A B d '' (Fold.lift d '' T) = (page A B d).f '' T := by
  rw [image_image]
  simp only [piece,Function.comp_apply,Fold.back]

private theorem two (f : Bool → Set Point) : (⋃ i, f i) = f false ∪ f true := by
  ext p
  rw [mem_iUnion]
  exact ⟨by rintro ⟨(_|_),k⟩ <;> first | exact .inl k | exact .inr k,
    by rintro (k|k); exact ⟨false,k⟩; exact ⟨true,k⟩⟩

include h
theorem body : h.atlas.fit '' box3 = A.solid ∪ B.solid := by
  rw [h.atlas.full,two]
  have e (d : Bool) : h.atlas.piece d '' h.atlas.dom d = (page A B d).solid :=
    (lifted (A:=A) (B:=B) d box3).trans (page A B d).full
  rw [e,e]
  rfl

theorem boundary : h.atlas.fit '' boxSurface = A.skin ∪ B.skin := by
  have e (d : Bool) : h.atlas.dom d ∩ boxSurface = Fold.lift d '' outer := Fold.border d
  rw [h.atlas.trace (E:=boxSurface) (W:=fun d => Fold.lift d '' outer) (fun _ v => v.1) e,two]
  have k (d : Bool) : h.atlas.piece d '' (Fold.lift d '' outer) = (page A B d).skin :=
    (lifted (A:=A) (B:=B) d outer).trans (page A B d).sides
  rw [k,k]
  rfl

theorem ball : Deform.BoundsBall (A.skin ∪ B.skin) := by
  refine ⟨A.solid ∪ B.solid,(Homeomorph.setCongr box_ball.symm).trans
    (embedCompact box3_compact h.atlas.cont h.atlas.inj h.body),
    (Homeomorph.setCongr box_sphere.symm).trans (embedCompact boxSurface_compact
      (h.atlas.cont.mono fun _ x => x.1) (h.atlas.inj.mono fun _ x => x.1)
      h.boundary),fun _ => rfl⟩

#print axioms ball
end Joined
end TriangleTree.Book.Jacket
