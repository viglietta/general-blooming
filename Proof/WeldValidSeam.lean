import WeldBase
import GateSurface
import GateDecision
noncomputable section
namespace Welded
open SaddleShell FiniteDrawing SaddleShell.DividerMotion SaddleShell.ActualFaces
open ContinuousBlooming.Drawings.Integer
open ContinuousBlooming.Drawings.Integer.Triangles (solid)
open ContinuousBlooming.Drawings.Integer.Gate
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
open Complexity
open Bridge.Emit (ones)
open FreeNet.Distributed.Twelve.ShellScale.Code (Flag Count)
open FiniteDrawing.Compile.Serial (Computes)
open PairedInteger FiniteDrawing.Compile
variable {X Y : Type} {s : X → Word} {t : Y → Word} {n : X → ℕ}
variable {f : X → File}
variable {i j : ∀ x, Rows (f x)}

theorem seam_cost (h : Computes s (fun x => code (f x))) 
    (a : Computes s (fun x => ones (i x).val)) (b : Computes s (fun x => ones (j x).val)) :
    Flag s (fun x => seam (f x) (i x) (j x)) := by
  have p := (RowFile.row (f:=f) (i:=i) h a).side false
  have q := (RowFile.row (f:=f) (i:=j) h b).side false
  have z := (Cloud.plane (p.union q)).change
    (q:=fun x => PlanarFace (polygon (solid (f x)) (i x) ∪ polygon (solid (f x)) (j x)))
    fun _ => (plane_union _ _).symm
  exact (jointTest (f:=f) (i:=i) (j:=j) h a b).both z
end Welded
end
