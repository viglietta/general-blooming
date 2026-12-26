import SolverSampleSides
import SolverBookStage
import DividerPoseSafeTogether

noncomputable section
namespace TriangleTree.Book.Clear
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleKin (V Side coords)
open SaddleMount
open Crossing FanSample
open scoped Classical
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512

open Comparisons Comparisons.Wing
variable {n : ℕ} {I : SingleCut.Instance n} {r δ : ℝ}
    {S : Space r (Fintype.card (A I))} {T : Space r (Fintype.card (B I))}
    {v : Blade I → ℝ} {P Q : V}

namespace Stage
variable (h : Stage S T v)
include h

theorem limits (b : Blade I) : -(r^10) ≤ 2*v b ∧ v b ≤ finish S T b := by
  have pos := S.pos
  rcases h with ⟨p,a,rfl⟩|g
  · have t := Front.small_dial S.toSmall a b
    refine ⟨by linarith only [t,neg_le_abs (Front.dial r p b)],le_trans ?_ (five_lt S T b).le⟩
    have f {x : ℝ} (z : |x| ≤ 5) : r^27*x/2 ≤ Front.five r :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (abs_le.mp z).2 (pow_pos pos 27).le) (by norm_num)
    rcases b with i|j
    · exact f (pair_bounds a.1.1 a.1.2.1 a.1.2.2 i .g).1
    exact f (pair_bounds a.1.1 a.1.2.1 a.1.2.2 .s j).2
  have f : 0 ≤ Front.five r := by unfold Front.five; positivity
  exact ⟨by linarith only [(g.span b).1,f,pow_pos pos 10],(g.span b).2⟩

theorem left_order (i j : A I) (l : (orderL I j).val < (orderL I i).val) :
    2*|v (.inl j)| ≤ r^10 ∨ v (.inl i) = stopL S i := by
  rcases h with ⟨p,a,rfl⟩|g
  · exact .inl (Front.small_dial S.toSmall a _)
  rcases g.left i j l with e|e
  · exact .inl (by rw [e]; exact Front.small_five S.toSmall)
  exact .inr e

theorem right_order (i j : B I) (l : (orderR I j).val < (orderR I i).val) :
    2*|v (.inr j)| ≤ r^10 ∨ v (.inr i) = stopR T i := by
  rcases h with ⟨p,a,rfl⟩|g
  · exact .inl (Front.small_dial S.toSmall a _)
  rcases g.right i j l with e|e
  · exact .inl (by rw [e]; exact Front.small_five S.toSmall)
  exact .inr e

variable (w : |δ| ≤ 3)
theorem sameRows (i j : A I) (l : (orderL I j).val < (orderL I i).val)
    (p : (rowChart S T w i).contains P) (q : (rowChart S T w j).contains Q)
    (touch : leftAt S i (v (.inl i)) P = leftAt S j (v (.inl j)) Q) :
    (orderL I i).val = (orderL I j).val + 1 ∧
      leftAt S i (v (.inl i)) P =
        Attach.vertex (Attach.leftChain (K:=I) S) .left r (orderL I i).val :=
  Junction.rows_separate S T w i j l p q (h.limits (.inl i)).1 (h.limits (.inl i)).2
    (h.left_order i j l) touch

theorem sameCols (i j : B I) (l : (orderR I j).val < (orderR I i).val)
    (p : (colChart S T w i).contains P) (q : (colChart S T w j).contains Q)
    (touch : rightAt T i (v (.inr i)) P = rightAt T j (v (.inr j)) Q) :
    (orderR I i).val = (orderR I j).val + 1 ∧
      rightAt T i (v (.inr i)) P =
        Attach.vertex (Attach.rightChain (K:=I) T) .right r (orderR I i).val :=
  Junction.cols_separate S T w i j l p q (h.limits (.inr i)).1 (h.limits (.inr i)).2
    (h.right_order i j l) touch

#print axioms limits
#print axioms sameRows
#print axioms sameCols
end Stage
end TriangleTree.Book.Clear
