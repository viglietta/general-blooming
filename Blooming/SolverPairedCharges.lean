import SolverPairedFlags
import SolverPairedTransfer
import SolverPairedTotal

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

theorem Platform.charged (h : Platform s B) (a : TileCode s (I:=I) i) (d : RawCode s B i k)
    (e : ∀ x, (B x).A.build.hinge (i x) (k x) ≠ none) :
    Scalar s (fun x => (B x).A.build.value (B x).μ (i x) (k x)) := by
  refine charged_total (T:=fun x => Tile (I x)) (fun x => (B x).A.build)
    (fun x => (B x).μ) i k h.scene.tiles e ?_
  intro Y u f g j b
  have H : Platform u (fun y => B (f y)) := h.lift f g
  exact ⟨H.target (i:=fun y => i (f y)) (j:=j) (k:=fun y => k (f y))
      (a.lift f g) (d.lift f g) b,
    ((H.scene.whole j b).angle.inset_read H.scene.params.depth_read).neg⟩

#print axioms Platform.charged
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
