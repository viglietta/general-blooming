import SolverFanClipLimits
import SolverBookDriven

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
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing Book.Attach
open Book.Clear (Driven rowTrim colTrim rowCycle colCycle)
open scoped Classical
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

structure Panels (r : ℝ) (C : Chart m) (s : Interval) (z : cyclic C.side C.corners)
    (b : ι → Face) (leaf : Fin (m+1) → Entry a) : Prop where
  limits : Limits r C
  lower : s.l ≤ r^142
  upper : 1-s.u ≤ r^142
  shape : ∀ k, (leaf k).model = (blade C s z).chain.face k
  poses : ∃ P Q : Placement, ∀ k, (leaf k).start = P ∧
    b (leaf k).label = transport Q (leaf k).model

variable {leaf : Fin (m+1) → Entry a}

theorem Panels.joint (p : Panels r C s z b leaf) (j : Fin m) :
    NearJoint b (leaf j.castSucc) (leaf j.succ) (spoke C j) C.apex
      (0,0) (window r) (toll r) := by
  obtain ⟨P,Q,y⟩ := p.poses
  exact p.limits.hinge p.lower p.upper z j (p.shape _) (p.shape _)
    ((y _).1.trans (y _).1.symm) (y _).2 (y _).2

theorem Panels.origin (p : Panels r C s z b leaf) :
    Close (coords C.apex) (radius r) := p.limits.inside 0 .apex

variable {n : ℕ} {I : SingleCut.Instance n} {δ θ : ℝ}
    {S : Space r (Fintype.card (A I))} {T : Space r (Fintype.card (B I))}

theorem rowPanels (w : |δ| ≤ 3) (i : A I) (s : Interval)
    (lo : s.l ≤ r^142) (hi : 1-s.u ≤ r^142)
    (site : Fin (rowTurns i+1) → Entry a)
    (shape : ∀ k, (site k).model = (rowTrim S T w i s).chain.face k)
    (pose : ∀ k, Driven S T θ (.inl (some i)) b (site k)) :
    Panels r (rowChart S T w i) s (rowCycle S T w i) b site :=
  ⟨rowLimits S T w i,lo,hi,shape,⟨_,_,fun k => ⟨(pose k).start,(pose k).stop⟩⟩⟩

theorem colPanels (w : |δ| ≤ 3) (j : B I) (s : Interval)
    (lo : s.l ≤ r^142) (hi : 1-s.u ≤ r^142)
    (site : Fin (colTurns j+1) → Entry a)
    (shape : ∀ k, (site k).model = (colTrim S T w j s).chain.face k)
    (pose : ∀ k, Driven S T θ (.inr (some j)) b (site k)) :
    Panels r (colChart S T w j) s (colCycle S T w j) b site :=
  ⟨colLimits S T w j,lo,hi,shape,⟨_,_,fun k => ⟨(pose k).start,(pose k).stop⟩⟩⟩

#print axioms Panels.joint
#print axioms rowPanels
#print axioms colPanels
end TriangleTree.FanSample.Clip
