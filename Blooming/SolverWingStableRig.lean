import SolverWingFaithful
import SolverWingRig
import SolverWingStableControls

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Pattern Comparisons.Wing
open Book.Attach Balance.Zigzag
open SaddleShell (Placement)
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

variable {k : ℕ} {I : SingleCut.Instance k} {r H : ℝ}
  {S : Space r (Fintype.card (A I))} {T : Space r (Fintype.card (B I))}

open scoped Classical
open FanSample (rowTurns colTurns rowChart colChart bound rowSlot colSlot)
open SaddleKin (leftD rightD leftH rightH intercept)
open SaddleMount.DividerPose (Pivot Site)
open SaddleKin (V sq)
variable {U : Type} [TopologicalSpace U]

open Blade.Joint (ContinuousAtPoints)
open Book.Attach.Backbone (direction moment)
open SaddleKin (coords)
variable {s t : U} {E G : U → Placement} {p : Data I}

variable {ι : Type} {F : U → ι → Face} {a : Fans.Layout I ι} {b : BoardSize I r (bound I)}
  {l h : ℝ} {L : LeftWing (I:=I) S G s p} {R : RightWing (I:=I) T E s p}
  {M : Center I S T E G s l h}

namespace Rig
variable (A : Rig a F b L R)

theorem necessaryNear [PreconnectedSpace U] (M : Center I S T E G s l h)
    (J : U → ι → Face) (near : ∀ x i, Faithful (r^47) (F x i) (J x i))
    (left : ∀ x, J x A.hubL = transport (G x) (coverL I S T l h))
    (right : ∀ x, J x A.hubR = transport (E x) (coverR I S T l h))
    (flat : ∃ u, (J t A.hubL).apex = (J t A.hubR).atPoint u)
    (safe : ∀ x, Safe (J x)) (start : ClosedBox p)
    (init : Completes (bits p) (FreeNet.Distributed.Twelve.init I)) : I.canReverse := by
  obtain ⟨q⟩ := measure L R M
  have z : (q.controls.center.spin t).1 = 0 :=
    q.at_target (F:=J) (i:=A.hubL) (j:=A.hubR) (left t) (right t) flat
  refine q.controls.necessaryNear (F:=fun x => Blade.Joint.rebase (E x) (F x))
    (s:=s) (t:=t) (M:=fun x => (A.reading.system x).back (E x)) (b:=b)
    (A.follows q) (fun x => Blade.Joint.rebase (E x) (J x))
    (fun x i => (near x i).rebased (E x))
    (fun x => Blade.Joint.safe (E x) (safe x))
    A.distinct M.order (fun x => q.left_rebase (F:=J) x (left x))
    (fun x => Blade.Joint.unplace_applied (right x)) ?_ A.initial (q.start_sides start)
    q.start_box q.start_side ?_ z
  · rwa [q.initial start]
  rwa [q.initial start]

#print axioms necessaryNear
end Rig
end TriangleTree.Crossing
