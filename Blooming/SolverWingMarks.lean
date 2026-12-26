import SolverFanApproximate
import SolverWingBudget

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open Blade.Joint.Error (Close norm_coords)
open SaddleShell (Point)
open SaddleKin (coords V)
open Blade.Joint (line mark)
namespace Budget
variable {r s t : ℝ} {d o : V}

theorem mark_square (d o : V) (s t : ℝ) :
    (mark d s - mark d t)^2 = Book.Spine.sq (line d o s - line d o t) := by
  rw [mark,mark,← sub_mul,mul_pow,Real.sq_sqrt (SaddleKin.sq_nn _)]
  simp only [line,coords,SaddleKin.add,SaddleKin.sm,Book.Spine.sq,Book.Spine.ip,
    Prod.fst_sub,Prod.snd_sub,SaddleKin.sq,SaddleKin.dot]
  ring

theorem mark_upper (p : SaddleMount.Pair.Small r)
    (a : Close (coords o) (radius r)) (b : Close (line d o s) (radius r)) :
    |mark d s| ≤ arm r := by
  have e := mark_square d o s 0
  have k : line d o 0 = coords o := by simp [line,coords,SaddleKin.add,SaddleKin.sm]
  rw [k,show mark d 0 = 0 by simp [mark],sub_zero] at e
  have g := b.sub a
  have w := g.bound
  change Book.Spine.sq (line d o s-coords o) ≤ (radius r+radius r)^2 at w
  rw [← e] at w
  exact (abs_le_of_sq_le_sq w g.nonneg).trans (by rw [← two_mul]; exact arm_upper p)

theorem mark_lower (h : 1 ≤ Book.Spine.sq (line d o s - line d o t)) :
    1 ≤ |mark d s - mark d t| := by
  rw [← mark_square] at h
  have u := sq_abs (mark d s - mark d t)
  nlinarith only [h,u,abs_nonneg (mark d s - mark d t)]

theorem spread (d : SaddleKin.Side) {a b : V} (h : 1 ≤ d.Y a - d.Y b) :
    1 ≤ Book.Spine.sq (coords a-coords b) := by
  rw [Book.Spine.square]
  simp only [SaddleShell.sqDist,coords]
  cases d <;> simp only [SaddleKin.Side.Y] at h <;>
    nlinarith only [h,sq_nonneg (a.x-b.x),sq_nonneg (a.y-b.y),sq_nonneg (a.z-b.z)]

#print axioms mark_upper
#print axioms mark_lower
#print axioms spread
end Budget
end TriangleTree.Crossing
