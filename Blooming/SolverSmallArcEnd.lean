import SolverSmallArcFrame
import SolverSmallArcReaders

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

theorem point_from_v {p : X → V} (a : VectorData s p) :
    Spatial s (fun x => SaddleKin.coords (p x)) := a

include h ord a in
theorem read_roll (i : ∀ x, A (I x)) (u : Computes s (fun x => Serial.code (i x)))
    {P : X → Point} (v : Spatial s P) :
    Spatial s (fun x => rollMap .left (r x) (orderL (I x) (i x)).val
      (rowRate (M x).S (i x)) (stopL (M x).S (i x)) (P x)) :=
  point_from_v (rowEnd h ord (fun x => (M x).S) a (i:=i) u v)

include h ord a c p
set_option maxHeartbeats 350000
theorem end_position (j : Corner) :
    Spatial (Book.Output.family s (fun x => RowFan (I x))) (fun y =>
      rollMap .left (r y.1) (orderL (I y.1) y.2.1).val (rowRate (M y.1).S y.2.1)
        (stopL (M y.1).S y.2.1) (nodes (((M y.1).rowsAt y.2.1).chain.face y.2.2) j)) := by
  let L := labels (fun x => RowFan (I x))
  have t := Computes.outer s L
  have w := (p.read h ord (fun x => (M x).S) (fun x => (M x).T) (fun x => (M x).w) a c).row
  exact read_roll (h.weaken L) (fun y => ord y.1) (fun y => M y.1) (a.lift Sigma.fst t)
    (fun y => y.2.1) (Computes.inner s L).fst (nodes_read w j)

theorem end_corner :
    CornersRead s (fun x (i : RowFan (I x)) =>
      rollMap .left (r x) (orderL (I x) i.1).val (rowRate (M x).S i.1)
        (stopL (M x).S i.1) ∘ nodes (((M x).rowsAt i.1).chain.face i.2)) :=
  end_position h ord M a c p

include k in
theorem end_moves : Read s (fun x => endTurn (M x)) :=
  (end_corner h ord M a c p).over (leftFoot h ord (fun x => (M x).S) a)
    (rightFoot h (fun x => (M x).T) a) (φ:=fun x => (M x).φ) k

#print axioms end_moves

end SweepTest
end TriangleTree.SmallTest
