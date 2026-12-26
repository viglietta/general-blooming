import StripPositiveSocketReady
import StripAimMirror
import StripSocketArm

noncomputable section
namespace PairedInteger.Strip.Socket
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.Hinge
open SaddleMount.Strip.Source
open SaddleMount.Strip (fresh)
open SaddleMount.Strip.Positive
open SaddleMount.EffectivePlane (Plane R lift inner lift_dot step step_pos)
open SaddleMount.ExplicitNormal (dot rotate reflect)
open SaddleKin (V Frame sm sq sub add)
open scoped Classical
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
variable {A B D N : Plane} {k m : ℕ} {pin : Fin m → Plane}

def asV (x : Vec) := SaddleKin.point (lift x)

theorem sq_lift (x y : Vec) : SaddleKin.dot (asV x) (asV y) = (dot x y:ℝ) := lift_dot x y
theorem unit_real {x : Vec} (a : dot x x = 1) : sq (asV x) = 1 := by
  rw [SaddleKin.sq,sq_lift,a,Rat.cast_one]

theorem cast_reflect (x y : Vec) (h : 0 < len (asV x)) :
    asV (reflect x y) = Align.reflect (SaddleKin.normalized (asV x)) (asV y) := by
  have e : asV (reflect x y) = sub (asV y)
      (sm (2*SaddleKin.dot (asV x) (asV y)/sq (asV x)) (asV x)) := by
    rw [SaddleKin.sq,sq_lift,sq_lift,SaddleMount.ExplicitNormal.dot_comm x y]
    ext <;> simp [asV,reflect,SaddleKin.point,lift,sm,sub]
  rw [e,Align.reflect,SaddleKin.normalized,←len_sq,Real.sqrt_sq h.le]
  change _ = sub (asV y) (sm (2*SaddleKin.dot (sm (1/len (asV x)) (asV x)) (asV y))
    (sm (1/len (asV x)) (asV x)))
  ext <;> simp only [sub,sm,SaddleKin.dot] <;> field_simp

theorem rotation_estimate {x y z : Vec} (hx : dot x x = 1) (hy : dot y y = 1)
    (hz : dot z z = 1) (near : sep (asV x) (asV y) ≤ 1) :
    sep (asV (rotate x y z)) (asV z) ≤ 4*sep (asV x) (asV y) := by
  have h := unit_real hx
  have u := unit_real hy
  have a : 0 < len (asV x) := (unit_len h).symm ▸ zero_lt_one
  obtain ⟨b,c⟩ := Align.halfway h u near
  have r : asV (x+y) = add (asV x) (asV y) := by
    ext <;> simp [asV,SaddleKin.point,lift,add]
  have e : SaddleKin.normalized (asV x) = asV x := by
    ext <;> simp [SaddleKin.normalized,h,sm]
  rw [SaddleMount.ExplicitNormal.rotate,cast_reflect _ _ (r.symm ▸ b),r,cast_reflect _ _ a,e]
  have p := Align.reflect_error (Align.normalizes b) h (Align.reflect (asV x) (asV z))
  rw [Align.twice h,Align.reflect_len h,unit_len (unit_real hz),mul_one] at p
  exact p.trans (mul_le_mul_of_nonneg_left c (by norm_num))

theorem crease_move (a : dot A.1 A.1 = 1) (n : dot N.1 N.1 = 1)
    (u : dot N.1 A.1 = 0) :
    sep (ray A) (ray (fresh (crease k) A N)) ≤ 2/(crease k:ℝ) := by
  let B := fresh (crease k) A N
  obtain ⟨x,_,_,_,v,_⟩ := SaddleMount.Strip.Source.turn a n u (crease_square k)
  have w : SaddleKin.dot (ray B) (ray A) = ((crease k:ℝ)^2-1)/((crease k:ℝ)^2+1) := by
    rw [show SaddleKin.dot (ray B) (ray A) = (dot B.1 A.1:ℝ) from lift_dot _ _,v]
    push_cast
    rfl
  have z : sq (ray A) = 1 := unit_real a
  have t : sq (ray B) = 1 := unit_real x
  have h : 0 < (crease k:ℝ) := by exact_mod_cast zero_lt_one.trans_le (crease_large k)
  apply (sq_le_sq₀ (sep_nonneg _ _) (by positivity)).mp
  rw [sep,len_sq,show sq (sub (ray A) (ray B)) = sq (ray A) + sq (ray B) -
    2*SaddleKin.dot (ray B) (ray A) by simp only [SaddleKin.sq,sub,SaddleKin.dot];ring,z,t,w]
  field_simp
  linarith

#print axioms crease_move
#print axioms rotation_estimate
end PairedInteger.Strip.Socket
end
