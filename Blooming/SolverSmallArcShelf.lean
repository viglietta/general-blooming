import SolverSmallArcBundle
import SolverSmallArcEnd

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

include h ord a c p z k
theorem blades_available : Available s (fun x => Blades (M x)) := by
  have L := Book.Output.rows h ord
  have R := Book.Output.cols h ord
  have u : Available s (fun x F => ∀ b i, F (westTurn (M x) b i)) :=
    Available.portions (P:=fun b x F => ∀ i, F (westTurn (M x) b i))
      (fun b => available L (west_moves h ord M a c p b))
  have v : Available s (fun x F => ∀ b i, F (eastTurn (M x) b i)) :=
    Available.portions (P:=fun b x F => ∀ i, F (eastTurn (M x) b i))
      (fun b => available R (east_moves h ord M a c p b))
  have w := available L (raised_moves h ord M a c p z)
  have y := available L (end_moves h ord M a c p k)
  exact ((u.pair v).pair (w.pair y)).implies (fun _ _ e => ⟨e.1.1,e.1.2,e.2.1,e.2.2⟩)

#print axioms blades_available

end SweepTest
end TriangleTree.SmallTest
