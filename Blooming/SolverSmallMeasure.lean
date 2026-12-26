import SolverBookReaderTwist
import SolverBookPage
import SolverBookDevelopmentNormal
import SolverSmallUniform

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

theorem radius_read (a : VectorData s (fun x => point (p x))) :
    Scalar s (fun x => radius (p x)) := a.square.sqrt

theorem vertex_read (a : PageData s f) (c : Corner) :
    VectorData s (fun x => point (c.get (f x))) := by
  cases c
  · exact a.apex
  · exact a.lo
  exact a.hi

theorem normal_read (a : PageData s f) : Scalar s (fun x => radius (normal (f x))) :=
  radius_read (p:=fun x => normal (f x)) ((a.lo.minus a.hi).wedge (a.apex.minus a.hi))

theorem ray_read (a : PageData s f) (c d : Corner) :
    Scalar s (fun x => radius (c.get (f x) - d.get (f x))) :=
  radius_read (p:=fun x => c.get (f x) - d.get (f x))
    ((vertex_read a c).minus (vertex_read a d))

theorem distinct_ray {g : Face} (h : 0 < Book.Spine.size g) {c d : Corner} (e : c ≠ d) :
    0 < radius (c.get g - d.get g) := by
  obtain ⟨a,k,l⟩ := Reader.with_ends e
  have p := edge_pos (f:=Reader.sort a g) (by rwa [Reader.sorted_size])
  change 0 < radius ((a .lo).get g - (a .hi).get g) at p
  rwa [k,l] at p

#print axioms normal_read
#print axioms distinct_ray

end TriangleTree.SmallTest
