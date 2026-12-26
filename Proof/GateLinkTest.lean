import GateLinks
import GateBounds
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

open Relation

theorem around {p : X → Point} (h : FileRead s f) (r : Spot s p) :
    Test s (fun x => ReflTransGen (fun a b => joint (solid (f x)) a b ∧
      p x ∈ corners (solid (f x)) a ∧ p x ∈ corners (solid (f x)) b)) := by
  apply paths (rows h) (fun x a b => joint (solid (f x)) a b ∧
      p x ∈ corners (solid (f x)) a ∧ p x ∈ corners (solid (f x)) b)
  intro Y t v j k c a b
  have u := fileLift h v c
  have d := r.lift v c
  exact (jointTest u a b).both ((has (folded u a) d).both (has (folded u b) d))

theorem linksTest (h : FileRead s f) : Flag s (fun x => Links (solid (f x))) := by
  apply everywhere (rows h) (fun x i j => ∀ p ∈ corners (solid (f x)) i,
    p ∈ corners (solid (f x)) j → ReflTransGen (fun a b => joint (solid (f x)) a b ∧
      p ∈ corners (solid (f x)) a ∧ p ∈ corners (solid (f x)) b) i j)
  intro Y t v i j c a b
  have u := fileLift h v c
  apply (folded u a).all
  intro Z k w p e r
  have d := fileLift u w e
  exact implies (has (folded d (indexLift b w e)) r)
    (around d r id _ _ (Computes.source k) (indexLift a w e) (indexLift b w e))

#print axioms linksTest
end ContinuousBlooming.Drawings.Integer.Gate
end
