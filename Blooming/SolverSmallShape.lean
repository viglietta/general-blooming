import SolverSmallEdges
import SolverSmallBudget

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

open SaddleShell (Point)
open SaddleKin (point)
open Book.Development
open Book.Attach (PageData)
open Blade.Joint (Corner)
open Blade.Joint.Error (Close)
variable {p : X → Point} {f : X → Face}
set_option synthInstance.maxSize 512

variable {V : X → Type} [∀ x, Layout (V x)] [∀ x, SerialTag (V x)]
    {g : ∀ x, A x → Face} {r : ∀ x, V x → Point}

theorem choose_shape (L : Listed s A) (H : Listed s V)
    (h : PageData (Computes.extend s (labels A)) (fun y => g y.1 y.2))
    (z : ∀ x i, 0 < Book.Spine.size (g x i))
    (w : VectorData (Computes.extend s (labels V)) (fun y => point (r y.1 y.2))) :
    ∃ a d b, Scalar s a ∧ Scalar s d ∧ Scalar s b ∧
      ∀ x, Shape (g x) (r x) (a x) (d x) (b x) := by
  obtain ⟨a,u,v⟩ := lower_edges (g:=g) L h z
  obtain ⟨d,i,j⟩ := lower_normal (g:=g) L h z
  obtain ⟨b,l,m⟩ := upper_radii (r:=r) H w
  exact ⟨a,d,b,u,i,l,fun x =>
    ⟨(v x).1,(j x).1,(m x).1,(m x).2,fun y => ((j x).2 y).le,(v x).2⟩⟩

#print axioms choose_shape

end TriangleTree.SmallTest
