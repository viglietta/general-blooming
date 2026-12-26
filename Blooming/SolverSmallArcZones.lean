import SolverSmallArcMoves
import SolverSmallArcBoard
import SolverSmallArcSpine
import SolverBookHingeGo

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

variable {n : ℕ} {I : SingleCut.Instance n} {r δ : ℝ}
variable (M : Source I r δ)

structure Boards (F : Stroke Corner → Prop) : Prop where
  west : ∀ j, F (placed M.swing (hold (triangle M.west j)))
  east : ∀ j, F (hold (triangle M.east j))
  across : ∀ j, F (SweepTest.across M (triangle M.west j))

def carried (A : Set Point) := spineRegion M.base.back M.φ A

theorem west_board : Covers (region M.west) (triangle M.west) :=
  board M.westMount M.swing _ M.west_vertex

theorem east_board : Covers (region M.east) (triangle M.east) :=
  board M.eastMount Book.Clear.unaltered _ M.east_vertex

variable {M} {F : Stroke Corner → Prop}
theorem Boards.early (h : Boards M F) :
    Footprint F (M.swing.f '' region M.west) :=
  Footprint.place ((west_board M).hold h.west)

theorem Boards.late (h : Boards M F) :
    Footprint F (carried M (region M.west)) :=
  (west_board M).spine _ M.pos.le M.le_pi h.across

theorem Boards.fixed (h : Boards M F) :
    Footprint F (region M.east) := (east_board M).hold h.east

theorem Blades.late (h : Blades M F) (i : A I) :
    Footprint F (carried M (westEnd M i)) :=
  ((tiled (M.rowsAt i)).map (roll_blend .left r (orderL I i).val (rowRate M.S i)
    (stopL M.S i))).spine _ M.pos.le M.le_pi (fun j => h.out ⟨i,j⟩)

#print axioms Boards.early
#print axioms Boards.late
#print axioms Blades.late

end SweepTest
end TriangleTree.SmallTest
