import GateProblem
import CoordAffine
noncomputable section
namespace Welded
open SaddleShell FiniteDrawing FiniteDrawing.Occurrence
open ContinuousBlooming.Drawings.Integer
open ContinuousBlooming.Drawings.Integer.Triangles (solid)
abbrev Rows (f : File) := Face (embed f)
abbrev Positions (f : File) := State (embed f)
def seam (f : File) (i j : Rows f) : Prop :=
  Gate.joint (solid f) i j ∧ PlanarFace (polygon (solid f) i ∪ polygon (solid f) j)
def inner (f : File) (i : Rows f) (p : Point) : Prop :=
  ∀ k, p ∈ polygon (solid f) k → k = i ∨ seam f i k
def locked (f : File) (y : Positions f) : Prop :=
  ∀ i j, seam f i j → ∀ a b, sqDist (y i a) (y j b) =
    sqDist (start (embed f) i a) (start (embed f) j b)
def clear (f : File) (y : Positions f) : Prop :=
  ∀ i j, ∀ P Q X,
    Separation.Graph (start (embed f) i) (y i) P X →
    Separation.Graph (start (embed f) j) (y j) Q X →
    inner f i P → inner f j Q → P = Q
end Welded
end
