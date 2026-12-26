import GateGeoRead
noncomputable section
namespace ContinuousBlooming.Drawings.Integer.Gate
open Complexity FiniteDrawing SaddleShell SaddleShell.DividerMotion SaddleShell.ActualFaces
open FiniteDrawing.Compile.Serial (Computes)
open scoped Classical
set_option maxHeartbeats 410000
set_option synthInstance.maxSize 512
set_option maxRecDepth 4096

open PairedInteger FiniteDrawing.Compile
variable {X Y : Type} {s : X → Word} {t : Y → Word}

open Set
open Triangles (solid)
variable {α : Type} {f : X → File}

def localCell (D : Data α) (i : α) :=
  PlanarFace (polygon D i) ∧ HasTriangle (polygon D i) ∧
  (∀ p ∈ points D false i, IsCorner (polygon D i) p) ∧
  ∀ p ∈ D i, ∀ q ∈ D i, sqDist p.1 q.1 = sqDist p.2 q.2

theorem row_local (h : RowFile s f) {i : ∀ x, Fin (Size (f x))}
    (u : Tally s (fun x => (i x).val)) : Can s (fun x => localCell (solid (f x)) (i x)) := by
  have a := h.row u
  have c : Cloud s (fun x => points (solid (f x)) false (i x)) := a.side false
  exact c.planar.both (c.triangle.both ((c.all
    (fun x p => IsCorner (polygon (solid (f x)) (i x)) p)
    (fun _ v _ p _ => Cloud.corner (c.lift v) p)).both a.rigid))

#print axioms row_local
end ContinuousBlooming.Drawings.Integer.Gate
end
