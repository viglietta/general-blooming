import GateWalk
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

variable {i j : ∀ x, Faces (f x)}

open Relation

theorem hinges (h : FileRead s f) : Test s (fun x => hinge (solid (f x))) := by
  intro Y t v j k c a b
  exact hingeTest (fileLift h v c) a b

theorem linked {z : X → Point × Point} (h : FileRead s f) (r : PairedSpot s z) :
    Test s (fun x => ReflTransGen (held (solid (f x)) (z x))) := by
  apply paths (rows h) (fun x => held (solid (f x)) (z x))
  intro Y t v j k c a b
  exact heldTest (fileLift h v c) (r.lift v c) a b

def Pins {α : Type} (D : Data α) (i j : α) := ∀ p ∈ D i, ∀ q ∈ D j, p.2 = q.2 →
    p = q ∧ ReflTransGen (held D p) i j

theorem pins (h : FileRead s f) (a : Index s i) (b : Index s j) :
    Flag s (fun x => Pins (solid (f x)) (i x) (j x)) := by
  unfold Pins
  apply (paired h a).all
  intro Y t v p c r
  apply ((paired h b).lift v c).all
  intro Z u w q d e
  have z := r.lift w d
  exact implies (sameSpot z.2 e.2) ((samePair z e).both
    (linked (fileLift h v c) r w _ _ d (indexLift (indexLift a v c) w d) (indexLift (indexLift b v c) w d)))

theorem netTest (h : FileRead s f) : Flag s (fun x => Net (solid (f x))) := by
  let R := fun x => hinge (solid (f x))
  have u := rows h
  have a := everywhere u (fun x => ReflTransGen (R x)) (by apply paths u R;intro Y t; exact @hinges X s f h Y t)
  have b := forest u R (by intro Y t; exact @hinges X s f h Y t)
  have c := everywhere u (fun x => Pins (solid (f x))) (by
    intro Y t v j k w p q
    exact pins (fileLift h v w) p q)
  apply (a.both (b.both c)).iff
  exact fun _ => ⟨fun e => ⟨e.1,e.2.1,e.2.2⟩,fun e => ⟨e.connected,e.tree,e.pins⟩⟩

#print axioms netTest
end ContinuousBlooming.Drawings.Integer.Gate
end
