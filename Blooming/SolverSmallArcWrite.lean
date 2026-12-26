import SolverSmallArcTurn
import SolverSmallArcCode
import SolverSmallThree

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

abbrev WindowData (s : X → Word) (w : X → Window) :=
  ∀ j, Scalar s (fun x => (w x).encode j)

abbrev StrokeData (s : X → Word) (w : X → Stroke J) :=
  ∀ j, Scalar s (fun x => (w x).encode j)

variable {d a b : X → V} {l r φ : X → ℝ} {p : X → J → Point} {w : X → Window}

theorem hinge_data (D : VectorData s d) (L : Scalar s l) (R : Scalar s r) :
    WindowData s (fun x => hinge (d x) (l x) (r x)) := by
  let z := Scalar.zero s
  let o := Scalar.one s
  let t := Scalar.numeral s 2
  rintro (_|⟨(_|(_|_)),(_|(_|_))⟩)
  exacts [D.square,t.neg.mul L,o,L.mul D.square,t.mul R,o.neg,R.neg.mul D.square,
    t,z,D.square.neg]

theorem spine_data (c : Scalar s (fun x => Real.cos (φ x))) :
    WindowData s (fun x => spine (φ x)) := by
  let z := Scalar.zero s
  let o := Scalar.one s
  rintro (_|⟨(_|(_|_)),(_|(_|_))⟩)
  exacts [o,z,o,z,c.sub o,z,o,o,z,z]

theorem vector_coordinate (D : VectorData s d) (i : Axis) :
    Scalar s (fun x => coord (SaddleKin.coords (d x)) i) := by
  rcases i with _|(_|_)
  exacts [D.fst,D.snd,D.thd]

theorem turn_data (W : WindowData s w) (D : VectorData s d) (A : VectorData s a)
    (P : ∀ j, Spatial s (fun x => p x j)) :
    StrokeData s (fun x => turnPath (w x) (d x) (a x) (p x)) := by
  rintro (j|⟨(_|(_|_)),i,k⟩)
  · exact W j
  · exact vector_coordinate (P i) k
  · exact vector_coordinate (D.wedge ((P i).minus A)) k
  · exact vector_coordinate (D.wedge (D.wedge ((P i).minus A))) k

theorem rotate_data (D : VectorData s d) (A : VectorData s a) (L : Scalar s l)
    (R : Scalar s r) (P : ∀ j, Spatial s (fun x => p x j)) :
    StrokeData s (fun x => rotate (d x) (a x) (l x) (r x) (p x)) :=
  turn_data (hinge_data D L R) D A P

theorem axis_data (A : VectorData s a) (B : VectorData s b) :
    VectorData s (fun x => direction (a x) (b x)) :=
  (B.minus A).scale ((Scalar.one s).div (B.minus A).square.sqrt)

theorem sweep_data (A : VectorData s a) (B : VectorData s b)
    (c : Scalar s (fun x => Real.cos (φ x))) (P : ∀ j, Spatial s (fun x => p x j)) :
    StrokeData s (fun x => sweep (a x) (b x) (φ x) (p x)) :=
  turn_data (spine_data c) (axis_data A B) A P

#print axioms sweep_data
#print axioms rotate_data

end SweepTest
end TriangleTree.SmallTest
