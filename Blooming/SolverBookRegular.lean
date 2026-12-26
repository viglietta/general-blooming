import DividerPoseAffine
import KinematicConvex
import ShellChart

noncomputable section
namespace TriangleTree.Book.Attach
open scoped Classical
set_option maxHeartbeats 360000
set_option synthInstance.maxSize 512

open SaddleKin SaddleMount.DividerPose
open SaddleShell (Placement mix3 sqDist Point)

structure Regular (h : Pivot) : Prop where
  norm : SaddleKin.sq h.d = 1
  circle : h.sn^2+h.cs^2=1
  cosine : 0 ≤ h.cs

namespace Regular

variable {h : Pivot} (v : Regular h)

include v in
theorem chart :
    U h.d (h.sn/(1+h.cs)) = h.sn ∧ B h.d (h.sn/(1+h.cs)) = 1-h.cs := by
  have p : 1+h.cs ≠ 0 := by linarith only [v.cosine]
  have a : 1+SaddleKin.sq h.d*(h.sn/(1+h.cs))^2 = 2/(1+h.cs) := by
    rw [v.norm]
    field_simp
    linarith only [v.circle]
  unfold U B
  rw [a]
  constructor
  · field_simp
  field_simp
  linarith only [v.circle]

include v in
theorem as_turn (p : V) : h.move p = turn h.d h.o (h.sn/(1+h.cs)) p := by
  rw [turn,v.chart.1,v.chart.2]
  rfl

include v in
theorem distance (p q : V) :
    SaddleKin.sq (sub (h.move p) (h.move q)) = SaddleKin.sq (sub p q) := by
  rw [v.as_turn,v.as_turn,SaddleKin.isometry]

theorem mix_eq (p q : Point) (u : ℝ) :
    point (mix3 p q u) = mix (point p) (point q) (point p) u := by
  ext <;> simp only [point,mix3,mix,add,sm,sub] <;> ring

theorem sq_eq (p q : Point) :
    sqDist p q = SaddleKin.sq (sub (point p) (point q)) := by
  simp only [sqDist,point,SaddleKin.sq,SaddleKin.dot,sub,pow_two]

def place (v : Regular h) : Placement where
  f p := coords (h.move (point p))
  cont := by
    simp only [Pivot.move,coords,add,sm,point,transform,cross,sub]
    fun_prop
  rigid p q := by rw [sq_eq,sq_eq]; exact v.distance _ _
  affine p q u := by
    rw [mix_eq,move_mix]
    exact congrArg coords (mix_eq (coords (h.move (point p))) (coords (h.move (point q))) u).symm

end Regular

#print axioms Regular.place
end TriangleTree.Book.Attach
