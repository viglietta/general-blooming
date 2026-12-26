import SolverFanShiftAxis
import SolverFanClipPanels

noncomputable section
namespace TriangleTree.Blade.Joint
open SaddleShell (Point Placement)
open SaddleKin (V coords)
open Crossing (transport Faithful)
open Crossing.Budget
open Error (Close)
set_option maxHeartbeats 360000
set_option maxRecDepth 4096

variable {ι : Type} {a b A B : ι → Face} {r ε : ℝ}
    {e f : Entry a} {p : Point} {d o : V} {z : FreeNet.Spin}
open FanSample (Chart cyclic)
open FanSample.Clip (Interval Panels spoke)
variable {m : ℕ} {C : Chart m} {s : Interval} {h : cyclic C.side C.corners}
    {leaf : Fin (m+1) → Entry a}

namespace Shift
variable (u : Shift a b A B r)
include u

theorem spoke_joint (p : Panels r C s h b leaf) (j : Fin m) :
    NearJoint B ((leaf j.castSucc).adjust A) ((leaf j.succ).adjust A)
      (spoke C j) C.apex (0,0) (window r) (toll r) := by
  obtain ⟨P,Q,y⟩ := p.poses
  have start := (y j.castSucc).1.trans (y j.succ).1.symm
  obtain ⟨l,t⟩ := (p.limits.moved p.lower p.upper).pins h j (p.shape _) (p.shape _)
    start (y _).2 (y _).2
  exact u.still p.limits.small (p.limits.axis j) l t start

theorem panel (p : Panels r C s h b leaf) (j : Fin (m+1)) :
    Faithful (r^100+r^100) (C.chain.face j) ((leaf j).adjust A).model := by
  apply u.face
  rw [p.shape]
  exact (p.limits.moved p.lower p.upper).faithful h j

#print axioms spoke_joint
#print axioms panel
end Shift
end TriangleTree.Blade.Joint
