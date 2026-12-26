import SolverWingTuning
import SolverWingTranslate
import SolverBookGap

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

abbrev BoardSize (I : SingleCut.Instance k) (r H : ℝ) :=
  Tuning r H (Fintype.card (A I)) (Fintype.card (B I)) (min (plan I).margin (1/4))

def quota (I : SingleCut.Instance k) := min (plan I).margin (1/4)
def paint (I : SingleCut.Instance k) (r : ℝ) := offset r (quota I)

structure Assembly (I : SingleCut.Instance k)
    (S : Space r (Fintype.card (A I))) (T : Space r (Fintype.card (B I))) where
  α : Cut (Fintype.card (A I)) → ℝ
  β : Cut (Fintype.card (B I)) → ℝ
  γ : Cut (Fintype.card (A I)) → ℝ
  δ : Cut (Fintype.card (B I)) → ℝ
  z : ℝ
  g : ℝ
  left : Angles (unit r) α γ
  right : Angles (unit r) β δ
  spine : Opening (footL I S) (footR I T) (unit r) z g

namespace Assembly
variable (w : Assembly I S T) (i : A I) (j : B I)

def L := placeL I S T w.left w.spine i
def R := placeR I T w.right j

def responseL := heightL I S w.α i-w.z
def responseR := -heightR I T w.β j

theorem gap (e : Edge (links I)) :
    (actual I S T).gap w.α w.β w.z e =
      w.responseL ((plan I).l e) - w.responseR ((plan I).r e) := by
  rw [height_gap,responseL,responseR]
  ring

theorem boundL :
    |w.responseL i| ≤ price (Fintype.card (A I)) (Fintype.card (B I)) := by
  unfold responseL price
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp (heightL_bound I S i w.left.bound),
    w.spine.lower,w.spine.upper,sq_nonneg ((Fintype.card (B I):ℝ)+1)]

theorem boundR :
    |w.responseR j| ≤ price (Fintype.card (A I)) (Fintype.card (B I)) := by
  unfold responseR price
  rw [abs_neg]
  linarith only [heightR_bound I T j w.right.bound,sq_nonneg ((Fintype.card (A I):ℝ)+1)]

variable (t : BoardSize I r H)
include t

theorem exactL :
    Support r (unit r) (abscissa I i) (ordinate I j) (w.responseL i) (unit r)
      (error (quota I)) (w.L i) := by
  refine ⟨w.responseL i,?_,fun _ => displacementL I S T i j t.guard.zoom.le t.thin w.left w.spine⟩
  rw [sub_self,abs_zero]
  exact div_nonneg (mul_nonneg t.guard.zoom.le t.guard.nonnegative) (by norm_num)

theorem exactR :
    Support r (unit r) (abscissa I i) (ordinate I j) (w.responseR j) (unit r)
      (error (quota I)) (w.R j) := by
  refine ⟨w.responseR j,?_,fun _ => displacementR I S T i j t.guard.zoom.le t.thin w.right⟩
  rw [sub_self,abs_zero]
  exact div_nonneg (mul_nonneg t.guard.zoom.le t.guard.nonnegative) (by norm_num)

theorem ordinaryL :
    Support r (unit r) (abscissa I i) (ordinate I j) 0 (r^44)
      (error (quota I)) (w.L i) := by
  refine ⟨w.responseL i,?_,fun _ => displacementL I S T i j t.guard.zoom.le t.thin w.left w.spine⟩
  rw [mul_zero,sub_zero]
  exact t.weak (w.boundL i)

theorem ordinaryR :
    Support r (unit r) (abscissa I i) (ordinate I j) 0 (r^44)
      (error (quota I)) (w.R j) := by
  refine ⟨w.responseR j,?_,fun _ => displacementR I S T i j t.guard.zoom.le t.thin w.right⟩
  rw [mul_zero,sub_zero]
  exact t.weak (w.boundR j)

#print axioms exactL
#print axioms exactR
#print axioms ordinaryL
#print axioms ordinaryR
end Assembly
end TriangleTree.Crossing
