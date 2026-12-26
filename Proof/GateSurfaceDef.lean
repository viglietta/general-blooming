import GateGeo
import GateShape
noncomputable section
namespace ContinuousBlooming.Drawings.Integer.Gate
open Complexity FiniteDrawing SaddleShell SaddleShell.DividerMotion SaddleShell.ActualFaces
open FiniteDrawing.Compile.Serial (Computes)
open scoped Classical
set_option maxHeartbeats 410000
set_option synthInstance.maxSize 512
set_option maxRecDepth 4096

variable {α : Type} {D : Data α}

structure Surface (D : Data α) : Prop where
  planar : ∀ i, PlanarFace (polygon D i)
  three : ∀ i, HasTriangle (polygon D i)
  extreme : ∀ i, ∀ p ∈ points D false i, IsCorner (polygon D i) p
  rigid : ∀ i, ∀ p ∈ D i, ∀ q ∈ D i, sqDist p.1 q.1 = sqDist p.2 q.2
  exactJoint : ∀ i j, i ≠ j → CommonFace (polygon D i) (polygon D j)
  nonflat : ∀ i j, joint D i j →
    ¬ PlanarFace (polygon D i ∪ polygon D j)
  developed : ∀ i j, i ≠ j → sheet D true i ∩ sheet D true j ⊆
    convexHull ℝ (points D true i ∩ points D true j)


theorem Geo.surface (h : Geo D) : Surface D := by
  refine ⟨h.planar,h.three,h.extreme,h.rigid,h.exactJoint,?_,h.developed⟩
  intro i j e
  obtain ⟨p,k⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) e.2)
  have l := Finset.mem_inter.mp k
  apply h.nonflat i j e.1
  refine ⟨p,subset_convexHull ℝ _ ?_,subset_convexHull ℝ _ ?_⟩
  · simpa [corners] using l.1
  simpa [corners] using l.2

#print axioms Geo.surface
end ContinuousBlooming.Drawings.Integer.Gate
end
