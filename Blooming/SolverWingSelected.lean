import SolverWingControls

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

theorem strict (boxp : ClosedBox (D.state x))
    (bw : box (D.left.input x) (D.right.input x) (D.opening x))
    (q : ∀ j, 0 ≤ D.side j x) : ∀ j, 0 < D.side j x := by
  rintro ((i|j)|(i|j))
  · have u := (pair_bounds (r:=D.state x) (z:=4) boxp.1 boxp.2.1 boxp.2.2 i .g).1
    rw [state,bundle_L] at u
    exact (D.rows i).root_pos S.toSmall (row_short S i) u (q (.inl (.inl i)))
  · have u := (pair_bounds (r:=D.state x) (z:=4) boxp.1 boxp.2.1 boxp.2.2 .s j).2
    rw [state,bundle_R] at u
    exact (D.cols j).root_pos T.toSmall (col_short T j) u (q (.inl (.inr j)))
  · exact D.left.strict S.toSmall i (bw.1 i) (q (.inr (.inl i)))
  exact D.right.strict T.toSmall j (bw.2.1 j) (q (.inr (.inr j)))

theorem open_sine (x : U) :
    unit r * D.opening x / Backbone.moment (footL I S) (footR I T) = (D.center.spin x).1 := by
  have p := (binding I S T).arm_pos
  have g : 0 < unit r := by have := S.pos; unfold unit; positivity
  rw [opening,mul_div_cancel₀ _ g.ne',mul_div_cancel_left₀ _ p.ne']

theorem spine_ok (bw : box (D.left.input x) (D.right.input x) (D.opening x))
    (c : 0 < D.center.side x) :
    Opening (footL I S) (footR I T) (unit r) (D.opening x) (D.center.side x) := by
  refine ⟨bw.2.2.1,bw.2.2.2,?_,c.le⟩
  rw [D.open_sine]
  exact D.center.circle (binding I S T).unit x

def assemble (bw : box (D.left.input x) (D.right.input x) (D.opening x))
    (c : 0 < D.center.side x) (q : ∀ j, 0 < D.side j x) : Assembly I S T where
  α := D.left.input x
  β := D.right.input x
  γ := D.left.facing x
  δ := D.right.facing x
  z := D.opening x
  g := D.center.side x
  left := D.left.angles S.pos bw.1 (fun i => q (.inr (.inl i)))
  right := D.right.angles T.pos bw.2.1 (fun j => q (.inr (.inr j)))
  spine := D.spine_ok bw c

theorem center_turn (x : U) (p : V) :
    D.center.angle (footL I S) x p =
      (spine (footL I S) (footR I T) (unit r) (D.opening x) (D.center.side x)).move p := by
  rw [D.center.pivot (binding I S T).unit,spine,D.open_sine]

#print axioms strict
#print axioms assemble
end Controls
end TriangleTree.Crossing
