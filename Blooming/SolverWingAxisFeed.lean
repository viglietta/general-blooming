import SolverWingProductRead
import SolverFanJointExtract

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

open SaddleKin (coords Side)
namespace Strip

def signed (d : Side) (x : ℝ) := match d with
  | .left => -x
  | .right => x

theorem along_mount (d : Side) (r a b t : ℝ) :
    coords (d.hinge (1/r^3) (r^10) b a t) =
    Blade.Joint.line (d.axis (r^10) a) (d.hinge (1/r^3) (r^10) b a 0) (signed d t) := by
  unfold Blade.Joint.line
  apply congrArg coords
  cases d <;> ext <;>
    simp only [Side.hinge,Side.axis,leftD,rightD,leftH,rightH,
      signed,SaddleKin.line,SaddleKin.add,SaddleKin.sm] <;> ring

theorem mount_axis {n : ℕ} (C : Balance.Chain n) (d : Side) (pr : 0 < r) (i : Fin n)
    (z : ℝ) (e : C.line i.val = z) :
    let a := C.slope i.val / Book.Attach.reach r
    let line := Blade.Joint.line (d.axis (r^10) a) (d.hinge (1/r^3) (r^10) z a 0)
    ∃ x y : ℝ, x ≠ y ∧ coords (vertex C d r i.val) = line x ∧
      coords (vertex C d r (i.val+1)) = line y := by
  have u := Book.Attach.strict C d pr (Nat.lt_succ_self i.val) i.isLt
  simp only [vertex,transverse] at u
  have v : signed d (travel r (C.time i.val)) ≠ signed d (travel r (C.time (i.val+1))) := by
    cases d
    · exact fun h => u.ne' (neg_injective h)
    exact u.ne'
  dsimp only
  rw [← e,edge_start C d pr i.isLt,edge_stop C d pr i.isLt]
  exact ⟨_,_,v,along_mount d _ _ _ _,along_mount d _ _ _ _⟩

open SaddleMount.DividerPose (slope)

theorem row_axis (S : Space r (Fintype.card (A I))) (i : A I) :
    let C := leftChain (K:=I) S
    let t := (orderL I i).val
    ∃ x y : ℝ, x ≠ y ∧
      coords (vertex C .left r t) = Blade.Joint.line (rowAxis S i) (rowOrigin S i) x ∧
      coords (vertex C .left r (t+1)) = Blade.Joint.line (rowAxis S i) (rowOrigin S i) y := by
  exact mount_axis (leftChain (K:=I) S) .left S.pos (orderL I i)
    (intercept (abscissa I i) (slope r (abscissa I i)) (1/r^3) (r^10))
    (by change interceptAt r 1 (orderL I i).val = _; rw [interceptAt,one_mul]; rfl)

theorem col_axis (T : Space r (Fintype.card (B I))) (j : B I) :
    let C := rightChain (K:=I) T
    let t := (orderR I j).val
    ∃ x y : ℝ, x ≠ y ∧
      coords (vertex C .right r t) = Blade.Joint.line (colAxis T j) (colOrigin T j) x ∧
      coords (vertex C .right r (t+1)) = Blade.Joint.line (colAxis T j) (colOrigin T j) y := by
  exact mount_axis (rightChain (K:=I) T) .right T.pos (orderR I j)
    (intercept (ordinate I j) (slope r (ordinate I j)) (-(1/r^3)) (r^10))
    (by change interceptAt r (-1) (orderR I j).val = _; rw [interceptAt,neg_one_mul]; rfl)

#print axioms row_axis
#print axioms col_axis
end Strip
end TriangleTree.Crossing
