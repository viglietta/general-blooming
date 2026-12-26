import GateTransportFace
import GateTransportNet
noncomputable section
namespace ContinuousBlooming.Drawings.Integer.Gate.Transport
open SaddleShell SaddleShell.ActualFaces SaddleShell.DividerMotion FiniteDrawing
open TriangleTree.Book.Jacket.Repaired (Frame)
open scoped Classical
set_option maxHeartbeats 410000
set_option synthInstance.maxSize 512
set_option maxRecDepth 4096
variable {α β : Type} {D : Data α} {E : Data β}
    (U : Frame) (q : Same D (U.rows E))


theorem body (i : α) : polygon D i = U.f '' polygon E (q.labels i) := by
  rw [q.polygon_eq,U.body]

theorem mapped (b : Bool) (i : α) :
    points D b i = U.f '' points E b (q.labels i) := by
  rw [points,q.records,Frame.rows,Finset.coe_image,Set.image_image,points,Set.image_image]
  cases b <;> rfl

theorem spread (b : Bool) (i : α) :
    sheet D b i = U.f '' sheet E b (q.labels i) := by
  rw [sheet,mapped U q,← U.blend.hull,sheet]

include q in
theorem geo (a : Geo E) : Geo D where
  planar i := by
    rw [body U q]
    exact (planar U).mpr (a.planar _)
  three i := by
    rw [body U q]
    exact three U (a.three _)
  extreme := by
    intro i p h
    rw [body U q]
    rw [mapped U q] at h
    obtain ⟨x,hx,rfl⟩ := h
    exact corner U (a.extreme _ _ hx)
  rigid := by
    intro i p hp r hr
    rw [q.records,Frame.rows] at hp hr
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hr
    simp only [Frame.pair,U.sq,a.rigid _ _ hx _ hy]
  exactJoint i j n := by
    rw [body U q,body U q]
    exact common_face U (a.exactJoint _ _ (q.labels.injective.ne n))
  nonflat i j n := by
    rw [body U q,body U q,U.inter,← Set.image_union,planar U]
    exact fun h => a.nonflat _ _ (q.labels.injective.ne n) (Set.image_nonempty.mp h)
  developed i j n := by
    rw [spread U q,spread U q,mapped U q,mapped U q,U.inter,U.inter,← U.blend.hull]
    exact Set.image_mono (a.developed _ _ (q.labels.injective.ne n))

#print axioms geo
end ContinuousBlooming.Drawings.Integer.Gate.Transport
end
