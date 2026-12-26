import SolverSmallArcFootprint
import SolverSmallArcPortion
import SolverSmallArcPlace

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

open SaddleKin (coords point)
open Set

def rollMap (d : Side) (r : ℝ) (i : ℕ) (a z : ℝ) (p : Point) :=
  SaddleKin.coords (roll d r i a z (point p))

theorem roll_blend (d : Side) (r : ℝ) (i : ℕ) (a z : ℝ) :
    Book.Jacket.Fill.Blend (rollMap d r i a z) := by
  intro x y e p q
  rw [show y = 1-x by linarith only [e]]
  exact congrArg SaddleKin.coords (roll_affine (d:=d) (r:=r) (i:=i) (a:=a) (t:=z)
    (A:=point p) (P:=point q) x)

def rail (d : Side) (r : ℝ) (i : ℕ) (a : ℝ) (b : Portion) (p : J → Point) :=
  let z := flat d r i a
  rotate (d.axis (r^10) a) (FanSample.hinge d r (interceptAt r (d.base 1) i) a 0)
    (b.start r z) (b.stop r z) p

theorem on_rail (d : Side) (r : ℝ) (i : ℕ) (a : ℝ) (b : Portion) (p : J → Point) :
    swept (rail d r i a b p) =
      traceSet (b.times r (flat d r i a)) (rollMap d r i a) (region p) := by
  ext x
  rw [rail,mem_rotate]
  apply exists_congr
  intro z
  apply and_congr_right
  intro _
  change x ∈ region (rollMap d r i a z ∘ p) ↔ x ∈ rollMap d r i a z '' region p
  rw [region,Set.range_comp,region,(roll_blend d r i a z).hull]

variable {F : Stroke J → Prop} {A : Set Point} {p : ι → J → Point}
    {d : Side} {r : ℝ} {i : ℕ} {a : ℝ} {b : Portion} {E : Placement}

theorem Covers.track (h : Covers A p)
    (f : ∀ j, F (rail d r i a b (p j))) :
    Footprint F (traceSet (b.times r (flat d r i a)) (rollMap d r i a) A) :=
  h.along _ _ (fun j => rail d r i a b (p j)) (fun _ => compact_hinge _ _ _)
    (fun _ => on_rail _ _ _ _ _ _) f

theorem Footprint.place (h : Footprint (fun t => F (placed E t)) A) :
    Footprint F (E.f '' A) := by
  rintro _ ⟨x,y,rfl⟩
  obtain ⟨t,f,k,m,l⟩ := h x y
  refine ⟨_,f,k,?_⟩
  rw [swept_placed]
  exact ⟨⟨x,m,rfl⟩,image_mono l⟩

#print axioms Covers.track
#print axioms Footprint.place

end SweepTest
end TriangleTree.SmallTest
