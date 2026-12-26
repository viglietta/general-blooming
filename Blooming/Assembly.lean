import SquarePorts
import ShellReferenceBlade
import PolygonOrthoSection
import PolygonOrthoDock
import PolygonOffsets
import Pattern
import PolygonOrthoScaleDyadic

noncomputable section
namespace SaddlePolygon.Ortho.Assembly
open FreeNet Boundary Offsets SaddleShell.EndShift
open SaddleShell (Model Ports)
variable {E V : Type} [Fintype E] [Fintype V]
variable {G : Network E V} {j₀ : V} {a : E → Bool} {μ : ℝ} {A : Outlines G j₀}

theorem count_pos (E V : Type) [Fintype E] [Fintype V] :
    0 < (basePoly E V).n (baseStart none) := by
  have h := sides E V
  omega

def sockets (E V : Type) [Fintype E] [Fintype V] : Ports (Pin E V) :=
  SaddleShell.Square.ports baseIndex (spare_zero E V) baseIndex_inj separate (count_pos E V)

variable (s : Scale G j₀ A μ) (ha : G.legal a)

include ha j₀ in
theorem limits : ∀ i, startAngle G a i ∈ Set.Icc (4*Real.pi/9) (5*Real.pi/9) :=
  chart_incl G j₀ (G.core_clear j₀ (G.ready_core (G.initial ha)))

def body : Model ((sockets E V).block none) μ :=
  SaddleShell.Square.model (count_pos E V)
    (baseK (baseShift μ (startAngle G a))) (compatible s (limits (j₀ := j₀) ha)).base
    (baseC (baseShift μ (startAngle G a)) s) (fun _ => rfl) (fun _ => rfl)
    (T μ) (compatible s (limits (j₀ := j₀) ha)).sized (base E V).place

def wing (i : Pin E V) : Model ((sockets E V).block (some i)) μ :=
  leafModel (sockets E V) G j₀ i (A i) (s.blade i)
    (bladeShift G j₀ i (A i) μ (startAngle G a))
    (leafBound (s.blade i) s.root (limits (j₀ := j₀) ha i))
    (T μ) ((compatible s (limits (j₀ := j₀) ha)).sizes i) a

def choosePanel : ∀ m, Model ((sockets E V).block m) μ
  | none => body s ha
  | some i => wing s ha i

theorem body_ref (i : Pin E V) (u p : ℝ) :
    (body s ha).outline.edge (baseIndex (some i)) u p = (sockets E V).attach i u p :=
  SaddleShell.Square.attach baseIndex (spare_zero E V) baseIndex_inj separate (count_pos E V) i u p

theorem wing_ref (i : Pin E V) (u p : ℝ) :
    (wing s ha i).outline.edge 0 u p = (sockets E V).attach i u p :=
  leafModel_attach _ _ _ _ _ _ _ _ _ _ _ _ _

end SaddlePolygon.Ortho.Assembly
