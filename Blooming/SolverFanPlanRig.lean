import SolverFanPlanPage
import SolverFanPlanBlade
import SolverFanJointHubPlan
import SolverFanJointInterior
import SolverWingStableRig

noncomputable section
namespace TriangleTree.Crossing
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing Book.Attach Balance.Zigzag
open Book.Attach.Backbone (direction moment)
open SaddleKin (V coords)
open Blade.Joint (Corners Entry World Shared)
open FanSample (bound rowChart colChart)
open scoped Classical
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

variable {ι α : Type} {f g : ι → Face} {D : FiniteDrawing.Data α}
    {rule : SaddleShell.ContactPolicy} {j : ι → α}
    {k : ℕ} {I : SingleCut.Instance k} {r : ℝ}
    {S : Space r (Fintype.card (A I))} {T : Space r (Fintype.card (B I))}
    {E G : Entry f} {l h : ℝ}

variable {p : Data I} {a : Fans.Layout I ι} {b : BoardSize I r (bound I)}

variable {J : Type} {W cost : ℝ} {P : Blade.Joint.Plan f g J W cost}
    {v : P.Display (r^47)}

structure ShadowRig (a : Fans.Layout I ι) (b : BoardSize I r (bound I))
    (p : Data I) (u : HubPlan I S T g E G l h) (v : P.Display (r^47)) where
  left : ShadowPage P (leftChain (K:=I) S) .left r (orderL I)
    (rowAxis S) (rowOrigin S) G (FreeNet.readL p)
  right : ShadowPage P (rightChain (K:=I) T) .right r (orderR I)
    (colAxis T) (colOrigin T) E (FreeNet.readR p)
  row : ∀ i, Blade.Joint.Plan.Fan v G (left.blade i)
    (rowChart S T b.modest i).chain (a.addrL i)
  col : ∀ i, Blade.Joint.Plan.Fan v E (right.blade i)
    (colChart S T b.modest i).chain (a.addrR i)

namespace ShadowRig
local instance : PreconnectedSpace Blade.Joint.Time :=
  isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc

variable {u : HubPlan I S T g E G l h} (B : ShadowRig a b p u v)
    (d : Corners D j f g) (M : FiniteDrawing.Motion D rule)

def rig : Rig a (v.screen d M) b (B.left.read d M) (B.right.read d M) where
  reading := ⟨v.moving d M,fun x i => (B.row i).linked d M x,
    fun x i => (B.col i).linked d M x,fun x i => (B.row i).same d M x,
    fun x i => (B.col i).same d M x⟩
  hubL := G.label
  hubR := E.label
  distinct := u.distinct
  rootL x i := (B.row i).first d M x
  rootR x i := (B.col i).first d M x
  startL i := (B.row i).initial d M
  startR i := (B.col i).initial d M

include B d in
theorem necessary (clean : Blade.Joint.PrivateInteriors D j f)
    (flat : ∃ w, (g G.label).apex = (g E.label).atPoint w)
    (start : ClosedBox p) (init : Completes (bits p) (FreeNet.Distributed.Twelve.init I))
    (motion : FiniteDrawing.Motion D rule) : I.canReverse := by
  refine (B.rig d motion).necessaryNear (t := Blade.Joint.four) (u.read d motion)
    (World motion j f) (v.near d motion (pow_nonneg b.pos.le 47))
    ?_ ?_ ?_ (d.safe motion clean) start init
  · intro x
    exact (d.located motion G x).trans (congrArg (transport (d.frame motion G x)) u.left)
  · intro x
    exact (d.located motion E x).trans (congrArg (transport (d.frame motion E x)) u.right)
  · change ∃ w, (World motion j f Blade.Joint.four G.label).apex =
      (World motion j f Blade.Joint.four E.label).atPoint w
    rw [d.finish,d.finish]
    exact flat

#print axioms rig
#print axioms necessary
end ShadowRig
end TriangleTree.Crossing
