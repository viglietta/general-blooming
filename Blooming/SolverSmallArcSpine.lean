import SolverSmallArcRail

noncomputable section
namespace TriangleTree.SmallTest
open Finset Bridge.Workspace Bridge.Workspace.Triangular.BoxCut
open FiniteDrawing.FiniteZero.Thom
open scoped Classical
set_option maxHeartbeats 200000

namespace SweepTest
open SaddleShell (Point)
variable {J ι : Type}

open Complexity FreeNet.Distributed.Twelve.ShellScale.Code
open SaddleKin (V)
open Book.Attach.Backbone (direction)
variable {X : Type} {s : X → Word}
set_option synthInstance.maxSize 512

open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FiniteDrawing.Compile.Serial (Computes)
open Serial (Layout Listed labels)

open SaddleShell (Placement)
open Book.Development
open Book.Jacket (FrameData)

open SaddleKin (Side)

open FanSample
open Book.Clear.Windows (Limits Phase)

open Set
open Book.Attach (Backbone)
open Book.Clear (opened)
variable {u v : V} {r φ : ℝ} {A : Set Point} {p : ι → J → Point}
  {F : Stroke J → Prop}

def spineRegion (a : Backbone r u v) (φ : ℝ) (A : Set Point) :=
  traceSet (Icc φ Real.pi) (fun θ => (opened a θ).f) A

theorem on_spine (a : Backbone r u v) (l : 0 ≤ φ) (h : φ ≤ Real.pi) (q : J → Point) :
    swept (sweep u v φ q) = spineRegion a φ (region q) := by
  ext x
  rw [mem_sweep l h]
  apply exists_congr
  intro θ
  apply and_congr_right
  intro _
  change x ∈ region ((opened a θ).f ∘ q) ↔ x ∈ (opened a θ).f '' region q
  rw [region_image]

theorem Covers.spine (h : Covers A p) (a : Backbone r u v)
    (m : 0 ≤ φ) (n : φ ≤ Real.pi) (f : ∀ i, F (sweep u v φ (p i))) :
    Footprint F (spineRegion a φ A) :=
  h.along _ _ (fun i => sweep u v φ (p i)) (fun _ => compact_spine m n)
    (fun _ => on_spine a m n _) f

#print axioms Covers.spine

end SweepTest
end TriangleTree.SmallTest
