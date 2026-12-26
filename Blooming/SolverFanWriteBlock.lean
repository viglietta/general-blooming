import SolverBookOutputZip
import SolverShellShiftShape
import SolverFanBallProperties

noncomputable section
namespace TriangleTree.Book.Jacket
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge.GateInit Bridge
open FiniteDrawing.Compile.Serial (Computes)
open Serial (Layout labels code Listed)
open Output (family vector_lift vector_cases vector_eq)
open SaddleShell (Point mix3)
open SaddleKin (V point coords)
open scoped Classical
set_option maxHeartbeats 230000
set_option synthInstance.maxSize 512
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 100000
variable {X : Type} {s : X → Word}
  {μ : X → ℝ} {n : X → ℕ}

namespace Block

structure Read (s : X → Word) (M : ∀ x, Profile (n x) (μ x)) : Prop where
  size : Count s (fun x => n x + 1)
  corners : ∀ b : Bool, VectorData (family s (fun x => Fin (n x+1)))
    (fun y => point (mark (M y.1) y.2 0 (Casing.depth b)))

theorem mixed {p q : X → Point} {t : X → ℝ}
    (a : VectorData s (fun x => point (p x))) (b : VectorData s (fun x => point (q x)))
    (k : Scalar s t) : VectorData s (fun x => point (mix3 (p x) (q x) (t x))) :=
  (a.scale ((Scalar.one s).sub k)).plus (b.scale k)

namespace Read
variable {M : ∀ x, Profile (n x) (μ x)} (h : Read s M)
    {Y : Type} {v : Y → Word} (k : Y → X) (p : Computes v (fun y => s (k y)))
    (i : ∀ y, Fin (n (k y)+1)) (a : Count v (fun y => (i y).val))
include h p a

theorem pin (b : Bool) :
    VectorData v (fun y => point (mark (M (k y)) (i y) 0 (Casing.depth b))) :=
  vector_lift (h.corners b) (fun y => ⟨k y,i y⟩) (p.pair a)

theorem tail (b : Bool) :
    VectorData v (fun y => point (mark (M (k y)) (i y) 1 (Casing.depth b))) := by
  refine vector_eq (h.pin k p (fun y => i y+1)
    (Count.nextIndex (h.size.lift k p) i a) b) (fun y => congrArg point ?_)
  exact Casing.next_mark _ _ (by cases b; exact ⟨le_rfl,zero_le_one⟩; exact ⟨zero_le_one,le_rfl⟩)

theorem at_mark {u z : Y → ℝ} (l : Scalar v u) (r : Scalar v z) :
    VectorData v (fun y => point (mark (M (k y)) (i y) (u y) (z y))) := by
  have m := mixed (h.pin k p i a false) (h.pin k p i a true) r
  have w := mixed (h.tail k p i a false) (h.tail k p i a true) r
  exact vector_eq (mixed m w l) (fun y => congrArg point (bilinear _ _ _ _).symm)

#print axioms at_mark
end Read
end Block
end TriangleTree.Book.Jacket
