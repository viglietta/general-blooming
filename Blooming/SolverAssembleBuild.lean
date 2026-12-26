import SolverAssembleSerial
import SolverAssembleContext

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open Complexity ConvexUnfolding SaddleShell SaddleShell.DividerMotion
open FiniteDrawing.Compile.Serial (Computes)
open SectionF.RegisteredListFold (encodeList)
open scoped Classical
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512
namespace Enumeration

variable {Z : Layout} (N : Plan Z)

theorem assembled (cost : Each source N)
    (p : VectorData (ticket N) (initial (Z:=Z)))
    (q : VectorData (ticket N) (finalPos (Z:=Z))) : Build := by
  have src : Computes source (fun x : SourceInput => Bridge.NCLWord.encode x.2) :=
    Computes.source source
  exact Build.by_rows (Z:=Z) (Computes.source source) (labels N)
    (fun x => (N x).all) (corner N) (fun y => (N y.1).entries y.2)
    (fun y => (N y.1).cover y.2) (fun x => (N x).get)
    (cost.write src) (words N) p q

#print axioms assembled
end Enumeration
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
