import SolverAssembleScene
import SolverAssemblePanel
import SolverPairedCompleteness

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open Complexity ConvexUnfolding SaddleShell SaddleShell.DividerMotion
open FiniteDrawing.Compile.Serial (Computes)
open SectionF.RegisteredListFold (encodeList)
open scoped Classical
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512
namespace Enumeration

theorem from_order (o : Order) : Build := from_platform (chosen_source o).platform

theorem complete (o : Order) (r : ContactPolicy) (b : Bool) :
    Complete (FiniteDrawing.Occurrence.Affine.onWord r b) :=
  (from_order o).complete r b

#print axioms from_order
#print axioms complete
end Enumeration
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
