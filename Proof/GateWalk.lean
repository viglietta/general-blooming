import GateForest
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

open ConvexUnfolding
open SectionF.RegisteredIteration SectionF.RegisteredListFold
open SectionI.Reg (budgetedW budgetedW_spec budgetedW_polyTime)
open SectionE.RegisteredPairMaps
open FreeNet.Distributed.Twelve.ShellScale.Code (encodeMap)


open Relation
variable {A : ∀ x, RelationOn (n x)}

theorem Test.lift (a : Test s A) (v : Y → X) (c : Computes t (fun y => s (v y))) :
    Test t (fun y => A (v y)) := by
  intro Z r w i j e b d
  exact a (fun z => v (w z)) i j (c.lift w e) b d

theorem everywhere (u : Count s n) (A : ∀ x, RelationOn (n x)) (a : Test s A) :
    Flag s (fun x => ∀ i j, A x i j) := by
  apply every u
  intro Y t v i c b
  apply every (u.lift v c)
  intro Z r w j e d
  exact a (fun z => v (w z)) _ j (c.lift w e) (indexLift b w e) d

theorem forest (u : Count s n) (A : ∀ x, RelationOn (n x)) (a : Test s A) :
    Flag s (fun x => Forest (A x)) := by
  have e : Count s (fun x => n x * n x) := PairedInteger.Tally.mul u u
  have g : Test s (fun x => evolve prune (A x) (n x*n x)) := by
    apply iterate u e a (fun _ => prune)
    intro Y t v B c r Z o w i j d p q
    refine (r w i j d p q).both ?_
    apply someAt (u.lift (fun z => v (w z)) (c.lift w d))
    intro W l z k t b
    exact (r (fun y => w (z y)) _ k (d.lift z t) (indexLift q z t) b).both
      (indices (indexLift p z t) b).neg
  apply (everywhere u (fun x i j => ¬evolve prune (A x) (n x*n x) i j) ?_).iff
    (fun _ => (forest_iff _).symm)
  intro Y t v i j c p q
  exact (g v i j c p q).neg

theorem paths (u : Count s n) (A : ∀ x, RelationOn (n x)) (a : Test s A) :
    Test s (fun x => ReflTransGen (A x)) := by
  have e : Count s (fun x => n x * n x) := PairedInteger.Tally.mul u u
  have g : Test s (fun x => evolve (grow (A x)) Eq (n x*n x)) := by
    apply iterate u e (A:=fun x => Eq) ?_ (fun x => grow (A x))
    · intro Y t v B c r Z o w i j d p q
      refine (r w i j d p q).either ?_
      apply someAt (u.lift (fun z => v (w z)) (c.lift w d))
      intro W l z k t b
      exact (r (fun y => w (z y)) _ k (d.lift z t) (indexLift p z t) b).both
        (a (fun y => v (w (z y))) k _ ((c.lift w d).lift z t) b (indexLift q z t))
    · intro Y t v i j c p q
      exact indices p q
  simp only [closure] at g
  exact @g

#print axioms paths
#print axioms forest
end ContinuousBlooming.Drawings.Integer.Gate
end
