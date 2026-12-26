import SolverSmallArcPlace
import SolverSmallArcHold
import SolverBookOutputCorners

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

variable {A : X → Type} [∀ x, Layout (A x)]

abbrev CornersRead (s : X → Word) {A : X → Type} [∀ x, Layout (A x)]
    (p : ∀ x, A x → J → Point) :=
  ∀ j, Spatial (Computes.extend s (labels A)) (fun y => p y.1 y.2 j)

variable {p : ∀ x, A x → J → Point}

theorem CornersRead.stationary (h : CornersRead s p) :
    Read s (fun x i => hold (p x i)) :=
  hold_data (p:=fun y : Sigma A => p y.1 y.2) h

theorem Read.place {E : X → Placement} {q : ∀ x, A x → Stroke J}
    (h : Read s q) (f : FrameData s E) : Read s (fun x i => placed (E x) (q x i)) :=
  place_data (f.lift Sigma.fst (Computes.outer s (labels A)))
    (t:=fun y : Sigma A => q y.1 y.2) h

theorem composition (f : ℝ → ℝ) {φ : X → ℝ} (k : Scalar s (fun x => f (φ x))) :
    Scalar (Computes.extend s (labels A)) (fun y => f (φ y.1)) :=
  k.lift Sigma.fst (Computes.outer s (labels A))

theorem liftRotation (g : V → V → ℝ → (J → Point) → Stroke J) (f : ℝ → ℝ)
    (read : ∀ {Y : Type} {v : Y → Word} {a b : Y → V} {φ : Y → ℝ} {q : Y → J → Point},
      VectorData v a → VectorData v b → Scalar v (fun y => f (φ y)) →
      (∀ j, Spatial v (fun y => q y j)) → StrokeData v (fun y => g (a y) (b y) (φ y) (q y)))
    {a b : X → V} {φ : X → ℝ} (h : CornersRead s p)
    (u : VectorData s a) (v : VectorData s b) (k : Scalar s (fun x => f (φ x))) :
    Read s (fun x i => g (a x) (b x) (φ x) (p x i)) := by
  have l := Computes.outer s (labels A)
  exact read (Y:=Sigma A) (v:=Computes.extend s (labels A)) (a:=fun y => a y.1) (b:=fun y => b y.1)
    (Book.Output.vector_lift u Sigma.fst l) (Book.Output.vector_lift v Sigma.fst l)
    (φ:=fun y => φ y.1) (composition f (φ:=φ) (A:=A) k) (q:=fun y => p y.1 y.2) h

theorem CornersRead.over {a b : X → V} {φ : X → ℝ} (h : CornersRead s p)
    (u : VectorData s a) (v : VectorData s b) (k : Scalar s (fun x => Real.cos (φ x))) :
    Read s (fun x i => sweep (a x) (b x) (φ x) (p x i)) :=
  liftRotation sweep Real.cos (fun {_ _ _ _ φ q} => sweep_data (φ:=φ) (p:=q))
    (φ:=φ) h u v k

#print axioms CornersRead.over
#print axioms Read.place

end SweepTest
end TriangleTree.SmallTest
