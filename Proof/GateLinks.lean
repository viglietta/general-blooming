import GateShape
noncomputable section
namespace ContinuousBlooming.Drawings.Integer.Gate
open SaddleShell FiniteDrawing
open scoped Classical
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

def Links {α : Type} (D : Data α) := ∀ i j, ∀ p ∈ corners D i, p ∈ corners D j →
    Relation.ReflTransGen (fun a b => joint D a b ∧ p ∈ corners D a ∧ p ∈ corners D b) i j
end ContinuousBlooming.Drawings.Integer.Gate
end
