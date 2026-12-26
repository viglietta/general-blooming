import IntegerTriangleHardShape
import DividerMotionIncidenceComplete
noncomputable section
namespace ContinuousBlooming.Drawings.Integer.Gate
open Complexity FiniteDrawing SaddleShell SaddleShell.DividerMotion SaddleShell.ActualFaces
open FiniteDrawing.Compile.Serial (Computes)
open scoped Classical
set_option maxHeartbeats 410000
set_option synthInstance.maxSize 512
set_option maxRecDepth 4096

variable {α : Type}

def points (D : Data α) (b : Bool) (i : α) : Set Point :=
  (if b then Prod.snd else Prod.fst) '' (↑(D i) : Set (Point × Point))

def sheet (D : Data α) (b : Bool) (i : α) := convexHull ℝ (points D b i)

structure Geo (D : Data α) : Prop where
  planar : ∀ i, PlanarFace (polygon D i)
  three : ∀ i, HasTriangle (polygon D i)
  extreme : ∀ i, ∀ p ∈ points D false i, IsCorner (polygon D i) p
  rigid : ∀ i, ∀ p ∈ D i, ∀ q ∈ D i, sqDist p.1 q.1 = sqDist p.2 q.2
  exactJoint : ∀ i j, i ≠ j → CommonFace (polygon D i) (polygon D j)
  nonflat : ∀ i j, i ≠ j → (polygon D i ∩ polygon D j).Nonempty →
    ¬ PlanarFace (polygon D i ∪ polygon D j)
  developed : ∀ i j, i ≠ j → sheet D true i ∩ sheet D true j ⊆
    convexHull ℝ (points D true i ∩ points D true j)

end ContinuousBlooming.Drawings.Integer.Gate
end
