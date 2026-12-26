import SolverWingOpeningState
import SolverWingHubControl
import SolverFanJointRebase

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open scoped Classical
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Pattern Comparisons.Wing
open Book.Attach Balance.Zigzag
open SaddleShell (Placement)
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

variable {k : ℕ} {I : SingleCut.Instance k} {r H : ℝ}
  {S : Space r (Fintype.card (A I))} {T : Space r (Fintype.card (B I))}

open FanSample (rowTurns colTurns rowChart colChart bound rowSlot colSlot)
open SaddleKin (leftD rightD leftH rightH intercept)
open SaddleMount.DividerPose (Pivot Site)
open SaddleKin (V sq)
variable {U : Type} [TopologicalSpace U]

open Blade.Joint (ContinuousAtPoints)
open Book.Attach.Backbone (direction moment)
open SaddleKin (coords)
variable {s t : U} {E G : U → Placement} {p : Data I}

variable {l h : ℝ} {L : LeftWing (I:=I) S G s p} {R : RightWing (I:=I) T E s p}
  {M : Center I S T E G s l h}

namespace Gauge
variable (a : Gauge L R M)

open SaddleKin (point)
theorem moved (P E : Placement) (f : V → V) (e : ∀ q, P.f (coords q) = E.f (coords (f q)))
    (g : Face) : transport P g = transport E (Controls.applyTo f g) := by
  have eq (x : SaddleShell.Point) : P.f x = E.f (coords (f (point x))) := e (point x)
  rw [transport,eq,eq,eq]
  rfl

theorem center_move (x : U) :
    transport (G x) (coverL I S T l h) =
      transport (E x) (a.controls.leftPage x (coverL I S T l h)) :=
  moved (G x) (E x) (a.center.angle (footL I S) x) (a.action x) _

theorem left_move (x : U) (i : A I) (g : Face) :
    transport (L.blade i x) g = transport (E x) (Controls.applyTo (a.controls.leftFace x i) g) := by
  apply moved
  intro q
  exact (a.left.acts i x q).trans (a.action x _)

theorem right_move (x : U) (j : B I) (g : Face) :
    transport (R.blade j x) g = transport (E x) (Controls.applyTo (a.controls.rightFace x j) g) := by
  exact moved _ _ _ (a.right.acts j x) _

variable {ι : Type} {F : U → ι → Face} {i j : ι}

theorem at_target (u : F t i = transport (G t) (coverL I S T l h))
    (v : F t j = transport (E t) (coverR I S T l h))
    (flat : ∃ w, (F t i).apex = (F t j).atPoint w) :
    (a.controls.center.spin t).1 = 0 := by
  rw [u,v] at flat
  exact Blade.Joint.flat_zero I S T (E:=E t) (F:=G t) (z:=a.center.spin t)
    (s:=l) (t:=h) (a.action t) flat

theorem left_rebase (x : U) (u : F x i = transport (G x) (coverL I S T l h)) :
    Blade.Joint.rebase (E x) (F x) i = a.controls.leftPage x (coverL I S T l h) :=
  Blade.Joint.unplace_applied (u.trans (a.center_move x))

#print axioms left_move
#print axioms at_target
end Gauge
end TriangleTree.Crossing
