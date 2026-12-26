import SolverDeformPerturb
import SolverTriangularSerialPair
import SolverSmallScalar

noncomputable section
namespace TriangleTree.SmallTest
open Finset Bridge.Workspace Bridge.Workspace.Triangular.BoxCut
open FiniteDrawing.FiniteZero.Thom
open scoped Classical
set_option maxHeartbeats 200000

open Complexity FreeNet.Distributed.Twelve.ShellScale.Code
variable {X : Type} {s : X → Word}
open Set Filter Topology
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FiniteDrawing.Compile.Serial (Computes)
open Serial (Layout Listed list labels)
variable {A : X → Type} [∀ x, Layout (A x)] [∀ x, SerialTag (A x)]

open Deform
open SaddleShell (Point)
open SaddleKin (point)
open Serial (code)
set_option synthInstance.maxSize 512
variable {M : ∀ x, Marks (A x)} {p q : ∀ x, A x → Point}

structure MarkData (s : X → Word) {A : X → Type} [∀ x, Layout (A x)]
    (M : ∀ x, Marks (A x)) : Prop where
  first : Computes s (fun x => code (M x).a)
  second : Computes s (fun x => code (M x).b)
  third : Computes s (fun x => code (M x).c)
  fourth : Computes s (fun x => code (M x).d)
  atPoint : Scalar (Computes.extend s (labels A)) (fun y => (M y.1).t y.2)

end TriangleTree.SmallTest
