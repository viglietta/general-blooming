import GateInput
import GateLinks
import GateSurfaceDef
noncomputable section
namespace ContinuousBlooming.Drawings.Integer.Gate
open SaddleShell FiniteDrawing
open scoped Classical
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
open Complexity
open Bridge.Emit (ones)
open FreeNet.Distributed.Twelve.ShellScale.Code (Flag Count)
open FiniteDrawing.Compile.Serial (Computes)
open Triangles (solid)
variable {X Y : Type} {s : X → Word} {t : Y → Word} {n : X → ℕ}


structure Legal (m : Model) (f : File) : Prop where
  listed : ∀ i, rowOK m f i
  faces : Surface (solid f)
  closed : Sphere (solid f)
  links : Links (solid f)
  net : Net (solid f)

def accepted (m : Model) : Language := fun w =>
  ∃ f : File, code f = w ∧ Legal m f

def problem (m : Model) (r : ContactPolicy) (b : Bool) : Language := fun w =>
  ∃ f : File, code f = w ∧ Legal m f ∧
    ∃ M : Motion (solid f) r, b = true → M.Strict

theorem ConstructionData.legal {m : Model} {f : File} (h : ConstructionData m f) (k : Links (solid f)) :
    Legal m f := ⟨h.listed,h.faces.surface,h.closed,k,h.net⟩

theorem Legal.general {m : Model} {f : File} (h : Legal m f) : Legal .general f := by
  refine ⟨fun i => ?_,h.faces,h.closed,h.links,h.net⟩
  obtain ⟨u,v,h,_⟩ := h.listed i
  exact ⟨u,v,h,trivial⟩

end ContinuousBlooming.Drawings.Integer.Gate
end
