import WeldBase
import SolverShellShiftFlags
namespace Welded
open ContinuousBlooming.Drawings.Integer
open FreeNet.Distributed.Twelve.ShellScale.Code (Flag)
open Complexity
open Bridge.Emit (ones)
open FiniteDrawing.Compile.Serial (Computes)

def SeamCost : Prop :=
  ∀ {X : Type} {s : X → Word} {f : X → File} {i j : ∀ x, Rows (f x)},
    Computes s (fun x => code (f x)) →
    Computes s (fun x => ones (i x).val) →
    Computes s (fun x => ones (j x).val) →
    Flag s (fun x => seam (f x) (i x) (j x))

end Welded
