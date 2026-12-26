import SolverAssembleBuild
import SolverAssembleInventory
import SolverPairedPanel

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open Complexity ConvexUnfolding SaddleShell SaddleShell.DividerMotion
open FiniteDrawing.Compile.Serial (Computes)
open SectionF.RegisteredListFold (encodeList)
open scoped Classical
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512
namespace Enumeration

set_option synthInstance.maxHeartbeats 100000
variable {Z : Layout}

def chosen (Z : Layout) : Plan Z := fun i => actual (model Z i)

theorem from_platform (h : Platform source (model Z)) : Build := by
  let N := chosen Z
  have a : Platform (ticket N) (fun z => model Z (orig z)) := h.lift orig (input N)
  have r : RawCode (ticket N) (fun z => model Z (orig z)) tile slot := number N
  obtain ⟨left,right,free⟩ := flags N
  have data := a.panel (a:=fun z : Samples Z => z.1.2) (j:=fun z : Samples Z => z.2)
    (tile_code N) r left right free
  exact assembled N (stock h) data.initial data.terminal

#print axioms from_platform
end Enumeration
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
