import SolverWingRaw
import SolverWingHubControl
import SolverWingVoyage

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

structure Follows (D : Controls U I S T) (M : ∀ x, Fans I (F x))
    (b : BoardSize I r (bound I)) : Prop where
  movingL : ∀ i, Blade.Moving fun x => ((M x).left i).pose
  movingR : ∀ j, Blade.Moving fun x => ((M x).right j).pose
  rigidL : ∀ x i, Blade.Isometric ((M x).left i).pose (rowChart S T b.modest i).chain.pose
  rigidR : ∀ x j, Blade.Isometric ((M x).right j).pose (colChart S T b.modest j).chain.pose
  left : ∀ x i, ((M x).left i).face 0 =
    applyTo (D.leftFace x i) ((rowChart S T b.modest i).chain.face 0)
  right : ∀ x j, ((M x).right j).face 0 =
    applyTo (D.rightFace x j) ((colChart S T b.modest j).chain.face 0)

theorem follow (a : D.Follows M b)
    (hs : ClosedBox (D.state x)) (energy : ∀ j, (M x).cost r j ≤ 10000)
    {u : Assembly I S T} (e : Matches D x u) (q : ∀ j, 0 < D.side j x) :
    (M x).Working u b (D.state x) := by
  refine ⟨hs,energy,a.rigidL x,a.rigidR x,?_,?_⟩
  · intro i
    exact (a.left x i).trans (conversion _ _ _ (D.readL x e q i) _)
  intro j
  exact (a.right x j).trans (conversion _ _ _ (D.readR x e q j) _)

variable [PreconnectedSpace U]

theorem necessary (a : D.Follows M b) (safe : ∀ x, Safe (F x))
    {i j : ι} {l h : ℝ} (ne : i ≠ j) (lt : l < h)
    (left : ∀ x, F x i = D.leftPage x (coverL I S T l h))
    (right : ∀ x, F x j = coverR I S T l h)
    {s t : U} (hs : ClosedBox (D.state s)) (bs : ∀ i, (M s).cost r i ≤ 10000)
    (qs : ∀ j, 0 ≤ D.side j s)
    (ws : box (D.left.input s) (D.right.input s) (D.opening s))
    (cs : 0 ≤ D.center.side s) (ha : Completes (bits (D.state s)) (init I))
    (flat : (D.center.spin t).1 = 0) : I.canReverse := by
  refine Fans.necessary I S T b F safe M a.movingL a.movingR D.state D.cont_state
    D.left.input D.right.input D.opening D.left.continuous D.right.continuous
    D.center.side (D.branch ne lt left right) D.side D.cont_side
    (fun _ => D.strict) ?_ (s:=s) (t:=t) hs bs qs ws cs ha ?_
  · intro x h₁ h₂ h₃ h₄ h₅
    obtain ⟨u,e⟩ := D.matched x h₃ h₄ h₅
    exact ⟨u,D.follow a h₁ h₂ e h₅,e.α,e.β,e.z⟩
  rw [opening,flat,mul_zero,zero_div]

#print axioms necessary
end Controls
end TriangleTree.Crossing
