import SolverWingHingeSpan
import SolverWingAxisFeed
import SolverWingGaugeRead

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

open Blade.Joint.Error (Close)
open SaddleKin (V Side coords)
open FanSample.Junction (track)
namespace Budget
variable {n : ℕ} {E : Type} [Fintype E] {d : Side}

open SaddleMount.DividerPose (slope)
open SaddleKin (intercept)

theorem row_anchor (S : Space r (Fintype.card (A I))) (i : A I) :
    Close (coords (rowOrigin S i)) (radius r) := by
  have u := anchor (rows I) S .left (orderL I i).isLt
  have k : (track (rows I) S .left).line (orderL I i).val =
      intercept (abscissa I i) (slope r (abscissa I i)) (1/r^3) (r^10) := by
    change interceptAt r 1 (orderL I i).val = _
    rw [interceptAt,one_mul]
    rfl
  dsimp only at u
  rw [k] at u
  exact u

theorem row_mount (S : Space r (Fintype.card (A I))) (T : Space r (Fintype.card (B I)))
    (a : BoardSize I r H) (i : A I) :
    let C := leftChain (K:=I) S
    let k := (orderL I i).val
    Axis r (rowAxis S i) (rowOrigin S i)
      (coords (vertex C .left r k)) (coords (vertex C .left r (k+1))) := by
  obtain ⟨t,u,_,l,v⟩ := Strip.row_axis S i
  exact ⟨row_nonzero S i,row_anchor S i,
    left_end (S:=S) (T:=T) (orderL I i).isLt.le,⟨t,u,l,v⟩,
    long (row_mass S a) a.toSmall .left (Nat.lt_succ_self _) (orderL I i).isLt⟩

theorem col_anchor (T : Space r (Fintype.card (B I))) (j : B I) :
    Close (coords (colOrigin T j)) (radius r) := by
  have u := anchor (cols I) T .right (orderR I j).isLt
  have k : (track (cols I) T .right).line (orderR I j).val =
      intercept (ordinate I j) (slope r (ordinate I j)) (-(1/r^3)) (r^10) := by
    change interceptAt r (-1) (orderR I j).val = _
    rw [interceptAt,neg_one_mul]
    rfl
  dsimp only at u
  rw [k] at u
  exact u

theorem col_mount (S : Space r (Fintype.card (A I))) (T : Space r (Fintype.card (B I)))
    (a : BoardSize I r H) (j : B I) :
    let C := rightChain (K:=I) T
    let k := (orderR I j).val
    Axis r (colAxis T j) (colOrigin T j)
      (coords (vertex C .right r k)) (coords (vertex C .right r (k+1))) := by
  obtain ⟨t,u,_,l,v⟩ := Strip.col_axis T j
  exact ⟨column_nonzero T j,col_anchor T j,
    right_end (S:=S) (T:=T) (orderR I j).isLt.le,⟨t,u,l,v⟩,
    long (col_mass T a) a.toSmall .right (Nat.lt_succ_self _) (orderR I j).isLt⟩

#print axioms row_mount
#print axioms col_mount
end Budget
end TriangleTree.Crossing
