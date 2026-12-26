import SolverFanJointEntry
import SolverWingGaugeRead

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

structure HubPlan (I : SingleCut.Instance k)
    (S : Space r (Fintype.card (A I))) (T : Space r (Fintype.card (B I)))
    (g : ι → Face) (E G : Entry f) (l h : ℝ) where
  left : G.model = coverL I S T l h
  right : E.model = coverR I S T l h
  distinct : G.label ≠ E.label
  start : Spin
  valid : Spin.valid (direction (footL I S) (footR I T)) start
  near : 0 ≤ 1-start.2
  lower : 0 ≤ moment (footL I S) (footR I T)*start.1/unit r
  upper : moment (footL I S) (footR I T)*start.1/unit r ≤ 1
  order : l < h
  lo : (g E.label).lo = (g G.label).lo
  hi : (g E.label).hi = (g G.label).hi
  initial : ∀ q : V, G.start.f (coords q) = E.start.f (coords
    (turnAt (direction (footL I S) (footR I T)) start (footL I S) q))

namespace HubPlan
variable (u : HubPlan I S T g E G l h) (d : Corners D j f g)
    (M : FiniteDrawing.Motion D rule)

include u in
theorem rim_match (v : ℝ) :
    E.start.f (coords (rim I S T v)) = G.start.f (coords (rim I S T v)) := by
  have w : Blade.Joint.line (direction (footL I S) (footR I T)) (footL I S)
      (v * Backbone.span (footL I S) (footR I T)) = coords (rim I S T v) :=
    Blade.Joint.trim_line (binding I S T) v
  rw [← w]
  have y := u.initial (SaddleKin.add (footL I S)
    (SaddleKin.sm (v * Backbone.span (footL I S) (footR I T))
      (direction (footL I S) (footR I T))))
  rw [Blade.Joint.spin_fixed] at y
  exact y.symm

def read : Center I S T (d.frame M E) (d.frame M G) Blade.Joint.zero l h where
  start := u.start
  valid := u.valid
  near := u.near
  lower := u.lower
  upper := u.upper
  order := u.order
  fixed := d.cont M E
  swing := d.cont M G
  pinL := d.seam M (e := E) (f := G)
    ⟨.lo,.lo,congrArg Face.lo u.right,congrArg Face.lo u.left,u.lo⟩ (u.rim_match l)
  pinH := d.seam M (e := E) (f := G)
    ⟨.hi,.hi,congrArg Face.hi u.right,congrArg Face.hi u.left,u.hi⟩ (u.rim_match h)
  initial q := by rw [d.origin,d.origin]; exact u.initial q

#print axioms read
end HubPlan
end TriangleTree.Crossing
