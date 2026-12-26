import SolverSmallArcBoard
import SolverBookOutputMarks
import SolverSmallArcBundle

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

open SaddleKin (Side)
open TriangleTree.Blade.Joint (Corner)
open FanSample

open Set
open FanSample.Deck (vertices weights_of_hull)
open SaddleKin (coords point)

open Book.Output (Marks)
variable {m : X → ℕ} {u : X → ℕ → Point}

abbrev CornersOf (m : ℕ) := Fin (2*m+4)
abbrev Triples (m : ℕ) := ThreeIds (CornersOf m)

theorem triples (p : Marks s m u) : Listed s (fun x => Triples (m x)) := by
  have l := Listed.fin (Count.add (Count.mul (Count.const s 2) p.size) (Count.const s 4))
  exact l.prod (l.prod l)

theorem triangle_data (p : Marks s m u) (j : Corner) :
    Spatial (Book.Output.family s (fun x => Triples (m x))) (fun y =>
      triangle (fun i : CornersOf (m y.1) => u y.1 i.val) y.2 j) := by
  let o := labels (fun x => Triples (m x))
  have k := Computes.outer s o
  have b := Computes.inner s o
  cases j
  · exact p.atIndex Sigma.fst k (k:=fun y => y.2.1.val) b.fst (fun y => y.2.1.isLt)
  · exact p.atIndex Sigma.fst k (k:=fun y => y.2.2.1.val) b.snd.fst (fun y => y.2.2.1.isLt)
  exact p.atIndex Sigma.fst k (k:=fun y => y.2.2.2.val) b.snd.snd (fun y => y.2.2.2.isLt)

#print axioms triples
#print axioms triangle_data

end SweepTest
end TriangleTree.SmallTest
