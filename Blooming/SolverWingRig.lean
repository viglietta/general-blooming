import SolverWingHubFaces
import SolverFanJointFollows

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

structure Rig (a : Fans.Layout I ι) (F : U → ι → Face) (b : BoardSize I r (bound I))
    (L : LeftWing (I:=I) S G s p) (R : RightWing (I:=I) T E s p) where
  reading : Fans.Reading S T a F b
  hubL : ι
  hubR : ι
  distinct : hubL ≠ hubR
  rootL : ∀ x i, F x (a.addrL i 0) =
    transport (L.blade i x) ((rowChart S T b.modest i).chain.face 0)
  rootR : ∀ x j, F x (a.addrR j 0) =
    transport (R.blade j x) ((colChart S T b.modest j).chain.face 0)
  startL : ∀ i n, F s (a.addrL i n) =
    transport (L.blade i s) ((rowChart S T b.modest i).chain.face n)
  startR : ∀ j n, F s (a.addrR j n) =
    transport (R.blade j s) ((colChart S T b.modest j).chain.face n)

namespace Rig
variable (A : Rig a F b L R)

theorem initial :
    ∀ j, ((A.reading.system s).back (E s)).cost r j ≤ 10000 := by
  rw [Fans.back_cost]
  exact A.reading.initial (fun i => ⟨_,A.startL i⟩) (fun j => ⟨_,A.startR j⟩)

theorem follows (q : Gauge L R M) :
    q.controls.Follows (fun x => (A.reading.system x).back (E x)) b :=
  A.reading.follows q.controls M.fixed
    (fun x i => (A.rootL x i).trans (q.left_move x i _))
    (fun x j => (A.rootR x j).trans (q.right_move x j _))

theorem necessary [PreconnectedSpace U] (M : Center I S T E G s l h)
    (left : ∀ x, F x A.hubL = transport (G x) (coverL I S T l h))
    (right : ∀ x, F x A.hubR = transport (E x) (coverR I S T l h))
    (flat : ∃ u, (F t A.hubL).apex = (F t A.hubR).atPoint u)
    (safe : ∀ x, Safe (F x)) (start : ClosedBox p)
    (init : Completes (bits p) (FreeNet.Distributed.Twelve.init I)) : I.canReverse := by
  obtain ⟨q⟩ := measure L R M
  have z : (q.controls.center.spin t).1 = 0 :=
    q.at_target (F:=F) (i:=A.hubL) (j:=A.hubR) (left t) (right t) flat
  refine q.controls.necessary (F:=fun x => Blade.Joint.rebase (E x) (F x))
    (s:=s) (t:=t) (M:=fun x => (A.reading.system x).back (E x)) (b:=b)
    (A.follows q) (fun x => Blade.Joint.safe (E x) (safe x))
    A.distinct M.order (fun x => q.left_rebase (F:=F) x (left x))
    (fun x => Blade.Joint.unplace_applied (right x)) ?_ A.initial (q.start_sides start)
    q.start_box q.start_side ?_ z
  · rwa [q.initial start]
  rwa [q.initial start]

#print axioms necessary
end Rig
end TriangleTree.Crossing
