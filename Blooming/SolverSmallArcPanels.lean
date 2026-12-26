import SolverSmallArcFrame
import SolverSmallArcListBoard
import SolverSmallArcZones
import SolverBookOutputChoice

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
open Book.Jacket (FrameData)

open SaddleKin (Side)
open TriangleTree.Blade.Joint (Corner)
open FanSample
open Book.Clear.Windows (Limits Phase)

open SaddleKin (point)
open Comparisons Comparisons.Wing
open Book.Attach (footL footR)
open Book.Clear (leftAt rightAt stopL stopR rowRate colRate opened)
open Book.Output (RowFan ColFan)
open Book.Jacket.Grid (Source)
open Set
set_option maxRecDepth 4096
set_option maxHeartbeats 340000

open Bridge
open Book.Clear.Writer (row col leftFoot rightFoot rowEnd)
variable {n : X → ℕ} {I : ∀ x, SingleCut.Instance (n x)} {r δ : X → ℝ}
    (h : Computes s (fun x => NCLWord.encode (I x))) (ord : ∀ x, Serial.Policy (I x))
    (M : ∀ x, Source (I x) (r x) (δ x))
    (a : Scalar s r) (c : Scalar s δ)
    (p : Book.Output.Inventory s I (fun x => (M x).file))
    (z : FrameData s (fun x => (M x).swing)) (k : Scalar s (fun x => Real.cos (M x).φ))

include p

theorem west_triangle : CornersRead s (fun x => triangle (M x).west) :=
  triangle_data p.left
theorem east_triangle : CornersRead s (fun x => triangle (M x).east) :=
  triangle_data p.right

include z in
theorem west_support :
    Read s (fun x i => placed (M x).swing (hold (triangle (M x).west i))) :=
  (west_triangle M p).stationary.place z

theorem east_support : Read s (fun x i => hold (triangle (M x).east i)) :=
  (east_triangle M p).stationary

include h ord a k in
theorem across_support :
    Read s (fun x i => across (M x) (triangle (M x).west i)) :=
  (west_triangle M p).over (leftFoot h ord (fun x => (M x).S) a)
    (rightFoot h (fun x => (M x).T) a) (φ:=fun x => (M x).φ) k

include h ord a z k in
theorem boards_available : Available s (fun x => Boards (M x)) := by
  have L := available (triples p.left) (west_support M p z)
  have R := available (triples p.right) (east_support M p)
  have D := available (triples p.left) (across_support h ord M a p k)
  exact (L.pair (R.pair D)).implies (fun _ _ l => ⟨l.1,l.2.1,l.2.2⟩)

#print axioms boards_available

end SweepTest
end TriangleTree.SmallTest
