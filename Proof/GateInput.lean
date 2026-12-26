import GateShape
import GateGeo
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

variable {f : X → File}

inductive Model where
  | general
  | triangular
  | bounded

def degree {α : Type} [Fintype α] (D : Data α) (p : Point) :=
  (Finset.univ.filter (fun i => p ∈ corners D i)).card

def limits {α : Type} [Fintype α] (m : Model) (D : Data α) (i : α) :=
  match m with
  | .general => True
  | .triangular => (corners D i).card = 3
  | .bounded => (corners D i).card ≤ 12 ∧
    ∀ p ∈ corners D i, degree D p = 3 ∨ degree D p = 4

def rowOK (m : Model) (g : File) (i : Fin (embed g).length) :=
  (corners (solid g) i).card = ((embed g).get i).length ∧
  (targets (solid g) i).card = ((embed g).get i).length ∧
  (∀ p ∈ solid g i, p.2.2.2 = 0) ∧ limits m (solid g) i

structure ConstructionData (m : Model) (g : File) : Prop where
  listed : ∀ i, rowOK m g i
  faces : Geo (solid g)
  closed : Sphere (solid g)
  net : Net (solid g)

end ContinuousBlooming.Drawings.Integer.Gate
end
