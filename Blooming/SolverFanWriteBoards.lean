import SolverFanWriteAxes
import SolverFanWriteOrientation
import SolverSampleShellSource
import SolverBookOutputInventory

noncomputable section
namespace TriangleTree.Book.Jacket
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge.GateInit Bridge
open FiniteDrawing.Compile.Serial (Computes)
open Serial (labels code Listed)
open Output (family vector_lift vector_cases vector_eq)
open SaddleShell (Point mix3)
open SaddleKin (V point coords)
open scoped Classical
set_option maxHeartbeats 230000
set_option synthInstance.maxSize 512
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 100000
variable {X : Type} {s : X → Word}
  {μ : X → ℝ} {n : X → ℕ}

open SaddleShell (Placement Side)
variable {Y : Type} {v : Y → Word} {m : X → ℕ} {φ : X → ℝ}
open Comparisons Comparisons.Wing FanSample
open SaddleKin (Frame)
open SaddlePolygon.Ortho (Slice)
open Paired (Spatial)
open Real
variable {r δ t : X → ℝ} {I : ∀ x, SingleCut.Instance (n x)}

namespace Grid
open Clear.Order
variable {a c : X → V} {E : X → Placement} {u : ∀ x, Fin (m x+1) → Point}

theorem board_read {d : SaddleKin.Side} (G : ∀ x, Base (r x) (a x) (c x))
    (axes : Paired.FrameData s (fun x => (G x).frame))
    (h : ∀ x, 2 ≤ m x) (w : ∀ x, strict d (u x))
    (size : Count s (fun x => m x + 1))
    (marks : Spatial (family s (fun x => Fin (m x+1))) (fun y => u y.1 y.2))
    (plane : ∀ x i, Front.depth (r x) (point (u x i)) = 0)
    (z : FrameData s E) (b : Bool) :
    Mounted.Read s (fun x => (G x).support ((G x).board (h x) (w x)) (E x) b) := by
  let D := labels (fun x => Fin (m x+1))
  have k := Computes.outer s D
  have U := (FrameData.reindex axes Sigma.fst k).localize (P:=fun y => u y.1 y.2) marks
  have V (x) (i) : (G x).slice.space (xyOn (u x i)) = u x i :=
    (G x).space (p:=point (u x i)) (plane x i)
  refine ⟨Polygon.coords_read (P:=fun x => (G x).board (h x) (w x)) size
    ⟨U.fst.change ?_,U.thd.change ?_⟩,z.compose
      ((FrameData.flat (G:=fun x => (G x).slice) axes).inserted b)⟩
  · exact fun y => congrArg (fun p => ((G y.1).frame.basis p).1) (V y.1 y.2).symm
  exact fun y => congrArg (fun p => ((G y.1).frame.basis p).2.2) (V y.1 y.2).symm

namespace Source
variable (M : ∀ x, Source (I x) (r x) (δ x))
    (axes : Paired.FrameData s (fun x => (M x).base.frame))
    (marks : Output.Inventory s I (fun x => (M x).file))
include axes marks

theorem west_data (z : FrameData s (fun x => (M x).swing)) :
    Mounted.Read s (fun x => (M x).westMount) :=
  board_read (u:=fun x => (M x).west) (fun x => (M x).base) axes
    (fun _ => by omega) (fun x => (M x).west_order)
    (Count.add (Count.add (Count.mul (Count.const s 2) marks.left.size) (Count.const s 3)) (Count.const s 1))
    marks.left.table (fun x i => ((M x).west_in i).level) z true

theorem east_data : Mounted.Read s (fun x => (M x).eastMount) :=
  board_read (u:=fun x => (M x).east) (fun x => (M x).base) axes
    (fun _ => by omega) (fun x => (M x).east_order)
    (Count.add (Count.add (Count.mul (Count.const s 2) marks.right.size) (Count.const s 3)) (Count.const s 1))
    marks.right.table (fun x i => ((M x).east_in i).level) (FrameData.identity s) false

#print axioms west_data
#print axioms east_data
end Source
end Grid
end TriangleTree.Book.Jacket
