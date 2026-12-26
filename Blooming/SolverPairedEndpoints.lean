import SolverPairedLanding
import SolverPairedAddresses
import SolverPairedLocal
import SolverPairedCharts
import SolverPairedParameters
import SolverPairedRoute

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open Complexity SaddleShell SaddleShell.DividerMotion
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512

section
variable {n : ℕ} {I : SingleCut.Instance n} (B : Model I)

theorem dock_frame : B.X.dock.frame = B.S.dock.basis :=
  B.A.dock_unique B.terminal

theorem dock_shift : B.X.dock.line.shift = width B.μ :=
  B.g.hub_free _ B.X.dock.positive

theorem finish_read (a : Label B) (j : Address B a) :
    stop B a j =
      B.S.dock.basis.symm (land (width B.μ) (depth B.μ) (mark B a j).rear
        (B.S.dock.basis (B.g.tree.carry 1 (mark B a j)))) := by
  rw [stop,net_position B.X.dock (mark B a j) (j.ordinary (B.g.corners a.1)),
    dock_frame,dock_shift]

end

variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
  {B : ∀ x, Model (I x)} {a : ∀ x, Label (B x)} {j : ∀ x, Address (B x) (a x)}

structure PanelData (s : Ω → Word) (B : ∀ x, Model (I x))
    (a : ∀ x, Label (B x)) (j : ∀ x, Address (B x) (a x)) : Prop where
  params : Parameters s B
  frame : FrameData s (fun x => sheetFrame (B x).Z (B x).S (a x).1)
  path : Route s (fun x => (B x).Z) (fun x => (B x).A.get) (fun x => (a x).1)
  rim : LocalData (A:=fun x => (B x).g.tree.plate (a x).1) (l:=fun x => (a x).2)
    s (fun x => (B x).g.corners (a x).1) j

namespace PanelData

theorem initial (h : PanelData s B a j) :
    Spatial s (fun x => start (B x) (a x) (j x)) := by
  simp only [start,Plate.Mark.start]
  exact h.path.folded (nominal_read h.frame (h.rim.folded h.params.depth_read))

theorem carry (h : PanelData s B a j) :
    Spatial s (fun x => (B x).g.tree.carry 1 (mark (B x) (a x) (j x))) :=
  h.path.landed (nominal_read h.frame (h.rim.open_rim h.params.depth_read))
    h.params.depth_read h.rim.rear

theorem terminal (h : PanelData s B a j) :
    Spatial s (fun x => stop (B x) (a x) (j x)) := by
  simp only [finish_read]
  have d := h.params.dock
  exact d.globalize (land_read (h.params.scale.pow 10) h.params.depth_read
    h.rim.rear (d.localize h.carry))

#print axioms initial
#print axioms terminal
end PanelData
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
