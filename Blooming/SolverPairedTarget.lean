import SolverPairedIncoming
import SolverTriangularSerialSelect

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open Complexity SaddleShell SaddleShell.DividerMotion
open FiniteDrawing.Compile.Serial (Computes)
open scoped Classical
set_option maxHeartbeats 280000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ}
  {I : ∀ x, SingleCut.Instance (n x)} {B : ∀ x, Model (I x)}
  {i j : ∀ x, Tile (I x)}
  {k : ∀ x, (page (B x) (i x)).original.Edge}

namespace Platform
variable (h : Platform s B) (a : TileCode s (I:=I) i)
  (b : RawCode s B i k) (c : TileCode s (I:=I) j)

include h a b c in
theorem target : Flag s (fun x => (B x).A.build.hinge (i x) (k x) = some (j x)) := by
  have g : Flag s (fun x => i x = j x) :=
    h.scene.tiles.same (i:=i) (j:=j) a c
  exact ((h.outgoing (i:=i) (j:=j) (k:=k) a b c).either
    ((h.any_in (i:=i) (k:=k) a b).both g)).iff
    (fun x => (known (B x) (i x) (k x) (j x)).symm)

#print axioms target
end Platform
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
