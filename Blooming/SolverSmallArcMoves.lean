import SolverSmallArcRail
import SolverSmallArcTiles
import SolverBookOutputLabels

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

def westTurn (b : Portion) (i : RowFan I) :=
  rail .left r (orderL I i.1).val (rowRate M.S i.1) b
    (nodes ((M.rowsAt i.1).chain.face i.2))

def eastTurn (b : Portion) (i : ColFan I) :=
  rail .right r (orderR I i.1).val (colRate M.T i.1) b
    (nodes ((M.colsAt i.1).chain.face i.2))

def raised (i : RowFan I) := placed M.swing (westTurn M .all i)

def across (p : Corner → Point) := sweep (footL I M.S) (footR I M.T) M.φ p

def endTurn (i : RowFan I) :=
  across M (rollMap .left r (orderL I i.1).val (rowRate M.S i.1) (stopL M.S i.1) ∘
    nodes ((M.rowsAt i.1).chain.face i.2))

def westTrail (i : A I) (b : Portion) :=
  traceSet (b.times r (stopL M.S i))
    (rollMap .left r (orderL I i).val (rowRate M.S i)) (panel (M.rowsAt i))

def eastTrail (i : B I) (b : Portion) :=
  traceSet (b.times r (stopR M.T i))
    (rollMap .right r (orderR I i).val (colRate M.T i)) (panel (M.colsAt i))

def westEnd (i : A I) :=
  rollMap .left r (orderL I i).val (rowRate M.S i) (stopL M.S i) '' panel (M.rowsAt i)

structure Blades (F : Stroke Corner → Prop) : Prop where
  west : ∀ b i, F (westTurn M b i)
  east : ∀ b i, F (eastTurn M b i)
  up : ∀ i, F (raised M i)
  out : ∀ i, F (endTurn M i)

variable {M} {F : Stroke Corner → Prop} (h : Blades M F)
include h
theorem Blades.western (i : A I) (b : Portion) :
    Footprint F (westTrail M i b) :=
  (tiled (M.rowsAt i)).track (fun j => h.west b ⟨i,j⟩)

theorem Blades.eastern (i : B I) (b : Portion) :
    Footprint F (eastTrail M i b) :=
  (tiled (M.colsAt i)).track (fun j => h.east b ⟨i,j⟩)

theorem Blades.lifted (i : A I) :
    Footprint F (M.swing.f '' westTrail M i .all) := by
  apply Footprint.place
  exact (tiled (M.rowsAt i)).track (fun j => h.up ⟨i,j⟩)

#print axioms Blades.lifted
#print axioms Blades.eastern

end SweepTest
end TriangleTree.SmallTest
