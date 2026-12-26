import SolverFanShiftBook

noncomputable section
namespace TriangleTree.Crossing
open Blade.Joint (hub_depth depth_spin)
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing Book.Attach
open Book.Attach.Backbone
open SaddleShell (Placement)
open Crossing (transport placed)
open SaddleKin (V coords point sub add sm Q cross)
open scoped Classical
set_option synthInstance.maxSize 512
set_option maxHeartbeats 440000

variable {r : ℝ}

structure HubPair (r : ℝ) (a b : V) where
  first : V
  second : V
  planeL : Front.depth r first = 0
  planeR : Front.depth r second = 0
  sideL : projected a b first < 0
  sideR : projected a b second < 0

namespace HubPair
variable {k : ℕ} {I : SingleCut.Instance k}
    {S : Space r (Fintype.card (A I))} {T : Space r (Fintype.card (B I))}
    {s t : ℝ} {E F : Placement} {z : Spin} (P : HubPair r (footL I S) (footR I T))

def left {a b : V} (Q : HubPair r a b) (l h : ℝ) := hub (trim a b l) (trim a b h) Q.first
def right {a b : V} (Q : HubPair r a b) (l h : ℝ) := hub (trim a b l) (trim a b h) Q.second

theorem shut {ι : Type} {D : ι → Face} {i j : ι}
    (ne : i ≠ j) (lt : s < t) (f : D i = P.left s t) (g : D j = P.right s t) : Book.Shut D := by
  have a : Q (1/r^3) (r^10) (footL I S) = 0 := vertex_on _ _ _ _
  have b : Q (1/r^3) (r^10) (footR I T) = 0 := vertex_on _ _ _ _
  exact hub_shut ne f g (trim_plane a b s) (trim_plane a b t)
    P.planeL P.planeR (trim_side P.sideL lt) (trim_side P.sideR lt)

theorem flat_zero
    (move : ∀ q : V, F.f (coords q) = E.f (coords (turnAt
      (direction (footL I S) (footR I T)) z (footL I S) q)))
    (inPlane : ∃ w, (transport F (P.left s t)).apex =
      (transport E (P.right s t)).atPoint w) :
    z.1 = 0 := by
  obtain ⟨w,h⟩ := inPlane
  rw [placed] at h
  change F.f (coords (P.first)) = _ at h
  rw [move] at h
  have a : Front.depth r (footL I S) = 0 := vertex_on _ _ _ _
  have b : Front.depth r (footR I T) = 0 := vertex_on _ _ _ _
  have l : Front.depth r P.first = 0 := P.planeL
  have g : Front.depth r P.second = 0 := P.planeR
  have eq := E.injective h
  have e := congrArg (fun x => Front.depth r (point x)) eq
  change Front.depth r (turnAt (direction (footL I S) (footR I T)) z
    (footL I S) (P.first)) = Front.depth r (point ((P.right s t).atPoint w)) at e
  have d : Front.depth r (point ((P.right s t).atPoint w)) = 0 :=
    hub_depth (trim_plane a b s) (trim_plane a b t) g w
  rw [depth_spin a b l,d] at e
  have n := mul_ne_zero (one_div_ne_zero (binding I S T).positive.ne') P.sideL.ne
  exact neg_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_right n)).resolve_right
    (by positivity))

end HubPair
end TriangleTree.Crossing
end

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

open FanSample (rowTurns colTurns rowChart colChart bound rowSlot colSlot)
open SaddleKin (leftD rightD leftH rightH intercept)
open SaddleMount.DividerPose (Pivot Site)
open SaddleKin (V sq)
variable {U : Type} [TopologicalSpace U]

open Book.Machine
namespace Controls
variable (D : Controls U I S T) {x : U}

variable {ι : Type} {F : U → ι → Face} {M : ∀ x, Fans I (F x)}
  {b : BoardSize I r (bound I)}

variable [PreconnectedSpace U]

theorem hubsNecessary (P : HubPair r (footL I S) (footR I T)) (a : D.Follows M b) (G : U → ι → Face)
    (near : ∀ x i, NearFace (r^47) (F x i) (G x i)) (safe : ∀ x, Safe (G x))
    {i j : ι} {l h : ℝ} (ne : i ≠ j) (lt : l < h)
    (left : ∀ x, G x i = D.leftPage x (P.left l h))
    (right : ∀ x, G x j = P.right l h)
    {s t : U} (hs : ClosedBox (D.state s)) (bs : ∀ i, (M s).cost r i ≤ 10000)
    (qs : ∀ j, 0 ≤ D.side j s)
    (ws : box (D.left.input s) (D.right.input s) (D.opening s))
    (cs : 0 ≤ D.center.side s) (ha : Completes (bits (D.state s)) (init I))
    (flat : (D.center.spin t).1 = 0) : I.canReverse := by
  have y : Book.Branch G D.opening D.center.side :=
    ⟨D.cont_opening,Spun.cont_side D.center,D.strict_center,fun x p h =>
      HubPair.shut (I:=I) (S:=S) (T:=T) P (D:=G x) ne lt ((left x).trans (D.at_zero x p h _)) (right x)⟩
  refine Fans.necessaryNear I S T b F G safe near M a.movingL a.movingR D.state D.cont_state
    D.left.input D.right.input D.opening D.left.continuous D.right.continuous
    D.center.side y D.side D.cont_side
    (fun _ => D.strict) ?_ (s:=s) (t:=t) hs bs qs ws cs ha ?_
  · intro x h₁ h₂ h₃ h₄ h₅
    obtain ⟨u,e⟩ := D.matched x h₃ h₄ h₅
    exact ⟨u,D.follow a h₁ h₂ e h₅,e.α,e.β,e.z⟩
  rw [opening,flat,mul_zero,zero_div]

end Controls
end TriangleTree.Crossing

end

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

theorem hubsNecessary [PreconnectedSpace U] (P : HubPair r (footL I S) (footR I T)) (M : Center I S T E G s l h)
    (J : U → ι → Face) (near : ∀ x i, Faithful (r^47) (F x i) (J x i))
    (left : ∀ x, J x A.hubL = transport (G x) (P.left l h))
    (right : ∀ x, J x A.hubR = transport (E x) (P.right l h))
    (flat : ∃ u, (J t A.hubL).apex = (J t A.hubR).atPoint u)
    (safe : ∀ x, Safe (J x)) (start : ClosedBox p)
    (init : Completes (bits p) (FreeNet.Distributed.Twelve.init I)) : I.canReverse := by
  obtain ⟨q⟩ := measure L R M
  have z : (q.controls.center.spin t).1 = 0 :=
    by
      rw [left t,right t] at flat
      exact HubPair.flat_zero (I:=I) (S:=S) (T:=T) P (E:=E t) (F:=G t) (z:=q.center.spin t) (s:=l) (t:=h) (q.action t) flat
  refine q.controls.hubsNecessary P (F:=fun x => Blade.Joint.rebase (E x) (F x))
    (s:=s) (t:=t) (M:=fun x => (A.reading.system x).back (E x)) (b:=b)
    (A.follows q) (fun x => Blade.Joint.rebase (E x) (J x))
    (fun x i => (near x i).rebased (E x))
    (fun x => Blade.Joint.safe (E x) (safe x))
    A.distinct M.order (fun x => Blade.Joint.unplace_applied ((left x).trans
      (Gauge.moved (G x) (E x) (q.center.angle (footL I S) x) (q.action x) _)))
    (fun x => Blade.Joint.unplace_applied (right x)) ?_ A.initial (q.start_sides start)
    q.start_box q.start_side ?_ z
  · rwa [q.initial start]
  rwa [q.initial start]

end Rig
end TriangleTree.Crossing

end

#print axioms TriangleTree.Crossing.Rig.hubsNecessary
