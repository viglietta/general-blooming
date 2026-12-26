import SolverSmallArcMoves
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

include h ord a c p

theorem west_moves (b : Portion) :
    Read s (fun x => westTurn (M x) b) := by
  let L := labels (fun x => RowFan (I x))
  have t := Computes.outer s L
  have f := row (h.weaken L) (fun y => ord y.1) (fun y => (M y.1).S) (a.lift Sigma.fst t)
    (i:=fun y => y.2.1) (Computes.inner s L).fst
  have w := (p.read h ord (fun x => (M x).S) (fun x => (M x).T) (fun x => (M x).w) a c).row
  exact rotate_data (f.axis .left) (f.hinge .left)
    (Portion.start_data (a.lift Sigma.fst t) (f.flat .left) b)
    (Portion.stop_data (a.lift Sigma.fst t) (f.flat .left) b) (nodes_read w)

theorem east_moves (b : Portion) :
    Read s (fun x => eastTurn (M x) b) := by
  let L := labels (fun x => ColFan (I x))
  have t := Computes.outer s L
  have f := col (h.weaken L) (fun y => (M y.1).T) (a.lift Sigma.fst t)
    (j:=fun y => y.2.1) (Computes.inner s L).fst
  have w := (p.read h ord (fun x => (M x).S) (fun x => (M x).T) (fun x => (M x).w) a c).col
  exact rotate_data (f.axis .right) (f.hinge .right)
    (Portion.start_data (a.lift Sigma.fst t) (f.flat .right) b)
    (Portion.stop_data (a.lift Sigma.fst t) (f.flat .right) b) (nodes_read w)

include z in
theorem raised_moves : Read s (fun x => raised (M x)) :=
  place_data (z.lift Sigma.fst (Computes.outer s (labels (fun x => RowFan (I x)))))
    (t:=fun y : Sigma (fun x => RowFan (I x)) => westTurn (M y.1) .all y.2)
    (west_moves h ord M a c p .all)

#print axioms west_moves
#print axioms raised_moves

end SweepTest
end TriangleTree.SmallTest
