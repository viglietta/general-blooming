import StripSocketPhysical

noncomputable section
namespace PairedInteger.Strip.Socket
open SaddleMount ExplicitNormal EffectivePlane TrianglePair.Approx TrianglePair.Approx.Quant
open SaddleMount.Strip (value)
set_option maxHeartbeats 280000

variable {m k j : ℕ} {a b c A B C : Plane} {p : Vec} {r s t : ℝ}

theorem spend (h : j+m ≤ k) : step k * 2^m ≤ step j := by
  apply (mul_le_mul_of_nonneg_right (step_down h) (show (0:ℝ) ≤ 2^m by positivity)).trans_eq
  rw [step_split,mul_assoc,show step m = 1/2^m by rfl,one_div,inv_mul_cancel₀ (by positivity),mul_one]

structure RowFit (m k : ℕ) (a A : Plane) (r : ℝ) : Prop where
  floor : step m ≤ r
  ideal : len (r • lift a.1) ≤ ((2:ℝ)^m)^2
  actual : within m A.1
  axis : err (lift A.1) (r • lift a.1) ≤ step k^2
  bound : |(A.2:ℝ)-r*(a.2:ℝ)| ≤ step k

theorem RowFit.loosen {i l : ℕ} (h : RowFit m k a A r) (f : m ≤ i) (g : l ≤ k) :
    RowFit i l a A r :=
  let u := pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀
    (show (1:ℝ) ≤ 2 by norm_num) f) 2
  ⟨(step_down f).trans h.floor,h.ideal.trans u,le_trans h.actual u,
    h.axis.trans (step2_down g),h.bound.trans (step_down g)⟩

theorem RowFit.deviation (h : RowFit m k a A r) (u : within m p) :
    |residual A (lift p)-r*(value p a:ℝ)| ≤ step k*(2^m+1) := by
  have z := (cauchy_sq (lift p) (lift A.1 - r • lift a.1)).trans
    (mul_le_mul u h.axis (nonneg _) (sq_nonneg _))
  rw [←mul_pow] at z
  have f := (sq_le_sq.mp z).trans_eq (abs_of_pos (mul_pos (by positivity) (step_pos _)))
  have e : residual A (lift p)-r*(value p a:ℝ) =
      inner (lift p) (lift A.1 - r • lift a.1) - ((A.2:ℝ)-r*(a.2:ℝ)) := by
    rw [value,Rat.cast_sub,←lift_dot]
    simp [EffectivePlane.residual,inner];ring
  rw [e]
  exact (abs_sub _ _).trans ((add_le_add f h.bound).trans_eq (by ring))

theorem RowFit.on (h : RowFit m k a A r) (u : within m p) (w : value p a = 0) :
    residual A (lift p)^2 ≤ (step k*2^(m+1))^2 := by
  have z := h.deviation u
  rw [w,Rat.cast_zero,mul_zero,sub_zero] at z
  apply sq_le_sq.mpr
  apply z.trans
  rw [abs_of_pos (mul_pos (step_pos _) (by positivity)),pow_succ]
  have z' : (1:ℝ) ≤ 2^m := one_le_pow₀ (by norm_num)
  exact mul_le_mul_of_nonneg_left (by linarith only [z']) (step_pos _).le

theorem triple_cell {x y z : R} (a : len x ≤ step k^2)
    (b : len y ≤ ((2:ℝ)^m)^2) (c : len z ≤ ((2:ℝ)^m)^2) :
    |triple x y z| ≤ step k * 2^(2*m) := by
  have u := (cross_bound y z).trans (mul_le_mul b c (nonneg _) (sq_nonneg _))
  have v := (cauchy_sq x (crossR y z)).trans (mul_le_mul a u (nonneg _) (sq_nonneg _))
  rw [←mul_pow,←mul_pow,←pow_add,←two_mul] at v
  exact (sq_le_sq.mp v).trans_eq (abs_of_pos (mul_pos (step_pos _) (by positivity)))

theorem RowFit.determinant (u : RowFit m k a A r) (v : RowFit m k b B s)
    (w : RowFit m k c C t) (z : safe m (det a b c)) (l : 6*m+3 ≤ k) :
    step (4*m) / 2 ≤ |(det A B C:ℝ)| := by
  let x := r • lift a.1
  let y := s • lift b.1
  let q := t • lift c.1
  have f : step (4*m) ≤ |triple x y q| := by
    have e : triple x y q = r*s*t*(det a b c:ℝ) := by
      rw [←triple_det];simp [x,y,q,triple,inner,crossR];ring
    have i := (step_pos _).trans_le u.floor
    have j := (step_pos _).trans_le v.floor
    have g := (step_pos _).trans_le w.floor
    have p := (step_pos m).le
    rw [e,abs_mul,abs_of_pos (mul_pos (mul_pos i j) g),show 4*m=m+m+m+m by omega,
      step_split (m+m+m) m,step_split (m+m) m,step_split]
    exact mul_le_mul (mul_le_mul (mul_le_mul u.floor v.floor p i.le) w.floor p
      (mul_pos i j).le) z p (mul_pos (mul_pos i j) g).le
  have h : triple (lift A.1) (lift B.1) (lift C.1) - triple x y q =
      triple (lift A.1-x) y q + triple (lift B.1-y) q (lift A.1) +
        triple (lift C.1-q) (lift A.1) (lift B.1) := by
    simp [triple,crossR,inner];ring
  rw [triple_det] at h
  have e := abs_sub_abs_le_abs_sub (triple x y q) (det A B C:ℝ)
  rw [abs_sub_comm,h] at e
  have t := e.trans ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (triple_cell u.axis v.ideal w.ideal) (triple_cell v.axis w.ideal u.actual)))
    (triple_cell w.axis u.actual v.actual)))
  have b := spend (j:=4*m+3) (m:=2*m) (k:=k) (by omega)
  rw [step_split,show step 3 = 1/8 by norm_num [step]] at b
  linarith only [f,b,t,step_pos (4*m)]

#print axioms RowFit.determinant
end PairedInteger.Strip.Socket
end
