import SolverFanClipJoint
import SolverFanClipTolerance
import SolverWingRadii
import SolverWingFanLength
import SolverWingLimits
import SolverSampleClipSides

noncomputable section
namespace TriangleTree.FanSample.Clip
open SaddleKin (V coords sub)
open SaddleShell (Point Placement)
open Blade.Joint (Corner Entry CloseShared NearJoint line)
open Blade.Joint.Error (Close)
open Crossing (Faithful transport)
open Book.Attach (trim)
set_option maxHeartbeats 350000
variable {m : ℕ} {C : Chart m} {s : Interval} {z : cyclic C.side C.corners}
    {ι : Type} {a b : ι → Face} {e f : Entry a} {ε r : ℝ}
open Crossing.Budget
open SaddleKin (Side)
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing Book.Attach
open scoped Classical
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

structure Limits (r : ℝ) (C : Chart m) : Prop where
  small : SaddleMount.Pair.Small r
  inside : ∀ j (c : Corner), Close (c.get (C.chain.face j)) (radius r)
  long : ∀ j, 1 ≤ Book.Spine.sq (coords C.apex - coords (C.sample j))

theorem Limits.moved (h : Limits r C) (lo : s.l ≤ r^142) (hi : 1-s.u ≤ r^142) :
    Moved (r^100) C s := by
  refine Moved.of_radius h.small (h.inside 0 .apex) ?_ lo hi
  rw [← C.before_zero]
  exact h.inside 0 .lo

theorem Limits.axis (h : Limits r C) (i : Fin m) :
    Axis r (spoke C i) C.apex (coords C.apex) (coords (C.sample i.castSucc)) :=
  Axis.ray (h.inside 0 .apex) (h.long i.castSucc)

theorem Limits.hinge (h : Limits r C) (lo : s.l ≤ r^142) (hi : 1-s.u ≤ r^142)
    (z : cyclic C.side C.corners) (i : Fin m)
    (before : e.model = (blade C s z).chain.face i.castSucc)
    (after : f.model = (blade C s z).chain.face i.succ)
    {T : Placement} (home : e.start = f.start)
    (l : b e.label = transport T e.model) (u : b f.label = transport T f.model) :
    NearJoint b e f (spoke C i) C.apex (0,0) (window r) (toll r) := by
  obtain ⟨p,q⟩ := (h.moved lo hi).pins z i before after home l u
  exact (h.axis i).still h.small le_rfl home p q

variable {k : ℕ} {I : SingleCut.Instance k} {δ : ℝ}
    (S : Space r (Fintype.card (A I))) (T : Space r (Fintype.card (B I)))
    (w : |δ| ≤ 3)

theorem rowLimits (i : A I) : Limits r (rowChart S T w i) :=
  ⟨S.toSmall,Crossing.Budget.row S T w i,
    fan_length (rows I) S .left (orderL I i).isLt (rowStrip δ i) (rowFits i w)
      (fun x => bounds T (orderR I (rowSite i x)).isLt) (rowLen i)⟩

theorem colLimits (j : B I) : Limits r (colChart S T w j) :=
  ⟨T.toSmall,Crossing.Budget.col S T w j,
    fan_length (cols I) T .right (orderR I j).isLt (colStrip δ j) (colFits j w)
      (fun x => bounds S (orderL I (colSite j x)).isLt) (colLen j)⟩

#print axioms Limits.hinge
#print axioms rowLimits
#print axioms colLimits
end TriangleTree.FanSample.Clip
