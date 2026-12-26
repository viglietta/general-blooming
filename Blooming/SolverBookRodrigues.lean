import SolverBookRegular

noncomputable section
namespace TriangleTree.Book.Attach
open scoped Classical
set_option maxHeartbeats 360000
set_option synthInstance.maxSize 512

open SaddleKin SaddleMount.DividerPose
open SaddleShell (Placement)

def rollPlace (d o : V) (t : ℝ) : Placement where
  f p := coords (turn d o t (point p))
  cont := by
    simp only [turn,coords,add,sm,point,transform,cross,sub]
    fun_prop
  rigid p q := by rw [Regular.sq_eq,Regular.sq_eq]; exact SaddleKin.isometry _ _ _ _ _
  affine p q u := by
    rw [Regular.mix_eq,turn_mix]
    exact congrArg coords (Regular.mix_eq (coords (turn d o t (point p)))
      (coords (turn d o t (point q))) u).symm

theorem rollPlace_eval (d o : V) (t : ℝ) (p : V) :
    (rollPlace d o t).f (coords p) = coords (turn d o t p) := rfl

#print axioms rollPlace
end TriangleTree.Book.Attach
