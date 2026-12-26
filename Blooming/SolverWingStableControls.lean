import SolverWingSuffices
import SolverWingStableVoyage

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

theorem necessaryNear (a : D.Follows M b) (G : U → ι → Face)
    (near : ∀ x i, NearFace (r^47) (F x i) (G x i)) (safe : ∀ x, Safe (G x))
    {i j : ι} {l h : ℝ} (ne : i ≠ j) (lt : l < h)
    (left : ∀ x, G x i = D.leftPage x (coverL I S T l h))
    (right : ∀ x, G x j = coverR I S T l h)
    {s t : U} (hs : ClosedBox (D.state s)) (bs : ∀ i, (M s).cost r i ≤ 10000)
    (qs : ∀ j, 0 ≤ D.side j s)
    (ws : box (D.left.input s) (D.right.input s) (D.opening s))
    (cs : 0 ≤ D.center.side s) (ha : Completes (bits (D.state s)) (init I))
    (flat : (D.center.spin t).1 = 0) : I.canReverse := by
  refine Fans.necessaryNear I S T b F G safe near M a.movingL a.movingR D.state D.cont_state
    D.left.input D.right.input D.opening D.left.continuous D.right.continuous
    D.center.side (D.branch (F:=G) ne lt left right) D.side D.cont_side
    (fun _ => D.strict) ?_ (s:=s) (t:=t) hs bs qs ws cs ha ?_
  · intro x h₁ h₂ h₃ h₄ h₅
    obtain ⟨u,e⟩ := D.matched x h₃ h₄ h₅
    exact ⟨u,D.follow a h₁ h₂ e h₅,e.α,e.β,e.z⟩
  rw [opening,flat,mul_zero,zero_div]

#print axioms necessaryNear
end Controls
end TriangleTree.Crossing
