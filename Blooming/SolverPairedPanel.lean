import SolverPairedShifts

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open Complexity SaddleShell SaddleShell.DividerMotion
open FiniteDrawing.Compile.Serial (Computes)
open scoped Classical
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ}
  {I : ∀ x, SingleCut.Instance (n x)} {B : ∀ x, Model (I x)}

theorem Platform.panel {a : ∀ x, Label (B x)} {j : ∀ x, Address (B x) (a x)}
    (h : Platform s B) (u : TileCode s (I:=I) (fun x => (a x).1))
    (k : RawCode s B (fun x => (a x).1) (fun x => (j x).edge))
    (along : Computes s (fun x => [(j x).along]))
    (high : Computes s (fun x => [(j x).high]))
    (swing : Computes s (fun x => [(j x).swinging])) :
    PanelData s B a j := by
  have t := h.scene.whole (fun x => (a x).1) u
  exact ⟨h.scene.params,t.disk.sheet,t.path,along,high,swing,
    h.shifted (i:=fun x => (a x).1) u k,
    h.shifted_neighbor (i:=fun x => (a x).1) u k false,
    h.shifted_neighbor (i:=fun x => (a x).1) u k true⟩

#print axioms Platform.panel
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
