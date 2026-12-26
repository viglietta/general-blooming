import StripAdditiveBound

noncomputable section
namespace PairedInteger.Strip.Socket
open SaddleMount ExplicitNormal EffectivePlane TrianglePair.Approx TrianglePair.Approx.Quant
open SaddleMount.Strip (value)
open SaddleMount.Strip.Source (normalBits rootPlane tangentPlane offset_accurate)
set_option maxHeartbeats 250000

variable {m k j : ℕ} {a b n y z : Plane} {p x : Vec}

open SaddleMount.Strip.Source (SmallCorrection)
open SaddleMount.Strip.Terminal (direction fraction)

structure Adjusted (k : ℕ) (n z : Plane) : Prop where
  axis : err (lift z.1) (normal n) ≤ step (normalBits k - 1)^2
  offset : |(z.2:ℝ)-weight n*(n.2:ℝ)| ≤ step (normalBits k - 1)
  lo : 1/4 ≤ dot z.1 z.1
  hi : dot z.1 z.1 ≤ 4

theorem correction_tiny (k : ℕ) : (1:ℚ)/2^(normalBits k) ≤ 1/4 := by
  rw [show (4:ℚ)=2^2 by norm_num]
  exact one_div_le_one_div_of_le (by norm_num) (pow_le_pow_right₀ (by norm_num)
    (by unfold normalBits;omega))

theorem add_control {d : Plane} (v : Near (normalBits k) n y) (f : SmallCorrection k d) :
    Adjusted k n (y+d) := by
  have e : step (normalBits k - 1) = 2*step (normalBits k) := by
    have t := step_split (normalBits k-1) 1
    rw [Nat.sub_add_cancel (show 1 ≤ normalBits k by unfold normalBits;omega),
      show step 1 = 1/2 by norm_num [step]] at t
    linarith only [t]
  have p : dot d.1 d.1 ≤ 1/16 := f.1.trans
    ((pow_le_pow_left₀ (by positivity) (correction_tiny k) 2).trans_eq (by norm_num))
  have u := SaddleMount.Strip.add_error (x:=y.1) (m:=1) (ε:=1) (by norm_num)
    (by rw [v.unit];norm_num) (y:=d.1) (by linarith only [p])
  have lo : 1/4 ≤ dot (y.1+d.1) (y.1+d.1) := by
    have z := SaddleMount.Strip.nn (y.1 + (2:ℚ) • d.1)
    rw [SaddleMount.Strip.spread,dot_scale,dot_comm d.1,dot_scale,dot_comm y.1 (_ • _),dot_scale,dot_comm d.1 y.1,v.unit] at z
    rw [SaddleMount.Strip.spread,v.unit]
    linarith only [p,z]
  refine ⟨?_,?_,lo,by rw [Prod.fst_add]; linarith only [u]⟩
  · have h := triangle (lift (y+d).1) (lift y.1) (normal n)
    have b : err (lift (y+d).1) (lift y.1) = (dot d.1 d.1:ℝ) := by
      rw [err,show lift (y+d).1 - lift y.1 = lift d.1 by ext <;> simp [lift],lift_len]
    rw [b] at h
    have t : (dot d.1 d.1:ℝ) ≤ step (normalBits k)^2 := by
      have a := (Rat.cast_le (K:=ℝ)).mpr f.1
      push_cast at a
      exact a
    rw [e]
    linarith only [h,v.axis,t]
  · have t : |(d.2:ℝ)| ≤ step (normalBits k) := by
      have a := (Rat.cast_le (K:=ℝ)).mpr f.2
      push_cast at a
      exact a
    rw [e,Prod.snd_add,Rat.cast_add,add_sub_right_comm]
    exact (abs_add_le _ _).trans ((add_le_add v.offset t).trans_eq (by ring))

theorem Adjusted.deviation {t : ℚ} (v : Adjusted k n z) (h : within m p)
    (p₀ : value p n = 0) (g : m ≤ k) (ht : |(t:ℝ)| ≤ step k) :
    residual (EffectivePlane.offset z t) (lift p)^2 ≤ (2*step k)^2 := by
  have f := cauchy_sq (lift p) (lift z.1 - normal n)
  have a := f.trans (mul_le_mul h v.axis (nonneg _) (sq_nonneg _))
  rw [←mul_pow] at a
  have e := (sq_le_sq.mp a).trans_eq (abs_of_pos (mul_pos (by positivity) (step_pos _)))
  have b : (2:ℝ)^m * step (normalBits k-1) ≤ step (k+1) := by
    have r := step_down (show m+(k+1) ≤ normalBits k-1 by unfold normalBits;omega)
    rw [step_split] at r
    apply (mul_le_mul_of_nonneg_left r (show (0:ℝ) ≤ 2^m by positivity)).trans_eq
    rw [←mul_assoc,step,mul_one_div,div_self (by positivity),one_mul]
  have o := v.offset.trans (step_down (show k+1 ≤ normalBits k-1 by unfold normalBits;omega))
  have s := e.trans b
  have l : residual (EffectivePlane.offset z t) (lift p) =
      inner (lift p) (lift z.1-normal n) - ((z.2:ℝ)-weight n*(n.2:ℝ)) - (t:ℝ) := by
    rw [←plane_point p₀]; simp [EffectivePlane.residual,inner,EffectivePlane.offset];ring
  rw [l]
  have w := (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add s o)) ht)
  rw [step_split,show step 1 = 1/2 by norm_num [step]] at w
  exact sq_le_sq.mpr ((w.trans (by linarith : _ ≤ 2*step k)).trans (le_abs_self _))

#print axioms add_control
#print axioms Adjusted.deviation
end PairedInteger.Strip.Socket
end
