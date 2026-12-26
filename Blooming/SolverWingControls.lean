import SolverWingHandles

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

def rowAxis (S : Space r (Fintype.card (A I))) (i : A I) :=
  leftD (r^10) ((leftChain (K:=I) S).slope (orderL I i).val/Book.Attach.reach r)

def colAxis (T : Space r (Fintype.card (B I))) (j : B I) :=
  rightD (r^10) ((rightChain (K:=I) T).slope (orderR I j).val/Book.Attach.reach r)

theorem row_short (S : Space r (Fintype.card (A I))) (i : A I) : sq (rowAxis S i) ≤ 3 := by
  have a := small_rate (rows I) S (sign .left) (orderL I i).isLt
  have h : Site r 0 _ 0 := ⟨S.toSmall,by rw [abs_zero]; have := S.pos; positivity,a,by norm_num⟩
  exact h.boxes.1.length

theorem col_short (T : Space r (Fintype.card (B I))) (j : B I) : sq (colAxis T j) ≤ 3 := by
  have a := small_rate (cols I) T (sign .right) (orderR I j).isLt
  have h : Site r 0 _ 0 := ⟨T.toSmall,by rw [abs_zero]; have := T.pos; positivity,a,by norm_num⟩
  exact h.boxes.2.1.length

abbrev IndexSet (I : SingleCut.Instance k) :=
  (A I ⊕ B I) ⊕ (Cut (Fintype.card (A I)) ⊕ Cut (Fintype.card (B I)))

structure Controls (U : Type) [TopologicalSpace U] (I : SingleCut.Instance k)
    (S : Space r (Fintype.card (A I))) (T : Space r (Fintype.card (B I))) where
  rows : ∀ i : A I, Spun U (rowAxis S i)
  cols : ∀ j : B I, Spun U (colAxis T j)
  left : Hand U (leftChain (K:=I) S) .left r
  right : Hand U (rightChain (K:=I) T) .right r
  center : Spun U (Backbone.direction (footL I S) (footR I T))

namespace Controls
variable (D : Controls U I S T)

def state (x : U) : Data I := bundle (fun i => (D.rows i).signal r x)
  (fun j => (D.cols j).signal r x)

def side : IndexSet I → U → ℝ
  | .inl (.inl i) => (D.rows i).side
  | .inl (.inr j) => (D.cols j).side
  | .inr (.inl i) => (D.left.arm i).side
  | .inr (.inr j) => (D.right.arm j).side

def opening (x : U) := Backbone.moment (footL I S) (footR I T) * (D.center.spin x).1 / unit r

theorem cont_side : ∀ j, Continuous (D.side j) := by
  rintro ((i|j)|(i|j))
  · exact (D.rows i).cont_side
  · exact (D.cols j).cont_side
  · exact (D.left.arm i).cont_side
  exact (D.right.arm j).cont_side

private theorem packed {E V : Type} {l : U → L E → ℝ} {q : U → R V → ℝ}
    (hl : ∀ i, Continuous fun x => l x i) (hr : ∀ i, Continuous fun x => q x i) :
    Continuous fun x => bundle (l x) (q x) := by
  unfold bundle
  refine Continuous.prodMk (Continuous.prodMk (continuous_pi ?_) (continuous_pi ?_)) (continuous_pi ?_)
  · intro i
    exact hl (.x i)
  · intro j
    exact hr (.b j)
  intro k
  cases k with
  | s => exact hl .s
  | t => exact hl .t
  | u => exact hl .u
  | v => exact hl .v
  | w => exact hl .w
  | g => exact hr .g
  | p => exact hr .p
  | q => exact hr .q

theorem cont_state : Continuous D.state :=
  packed (l:=fun x i => (D.rows i).signal r x) (q:=fun x j => (D.cols j).signal r x)
    (fun i => (D.rows i).cont_signal r) (fun j => (D.cols j).cont_signal r)

#print axioms cont_state
end Controls
end TriangleTree.Crossing
