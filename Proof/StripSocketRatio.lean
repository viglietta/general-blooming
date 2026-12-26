import StripSocketApprox

noncomputable section
namespace PairedInteger.Strip.Socket
open SaddleMount ExplicitNormal EffectivePlane TrianglePair.Approx TrianglePair.Approx.Quant
open SaddleMount.Strip (value)
open SaddleMount.Strip.Source (normalBits rootPlane tangentPlane offset_accurate)
set_option maxHeartbeats 250000

variable {m k j : ℕ} {a b n y z : Plane} {p x : Vec}

open SaddleMount.Strip.Terminal (direction fraction)
open SaddleMount.Strip (parameter parameter_large)

theorem dot_small {u v : Vec} (hu : dot u u = 1) (hv : dot v v = 1) :
    |(dot u v:ℝ)| ≤ 1 := by
  have s := cauchy_sq (lift u) (lift v)
  rw [lift_dot,unit_lift hu,unit_lift hv,one_mul] at s
  exact (sq_le_one_iff_abs_le_one _).mp s

theorem Target.direction_error (v : Target a b n p x) (h : budget a b n p x ≤ m) (g : m ≤ k)
    (f : Near (normalBits k) b z) (hy : dot y.1 y.1 = 1) :
    |(dot (direction z x) y.1:ℝ) - (dot x y.1:ℝ)| ≤ step (k+1) := by
  have e := perturb (v.estimates h).2.2.2 f g
  have o : inner (lift x) (normal b) = 0 := by
    have t : inner (lift x) (normal b) = weight b * (dot x b.1:ℝ) := by
      rw [←lift_dot];simp [normal,inner];ring
    rw [t,v.basis,Rat.cast_zero,mul_zero]
  rw [lift_dot,o,sub_zero] at e
  rw [SaddleMount.Strip.Terminal.direction,dot_sub,dot_scale,Rat.cast_sub,Rat.cast_mul,sub_right_comm,sub_self,
    zero_sub,abs_neg,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (dot_small f.unit hy)).trans e

theorem Target.denominator (v : Target a b n p x) (h : budget a b n p x ≤ m)
    (g : 2*m+1 ≤ k) (f : Near (normalBits k) b z) (w : Near (normalBits k) a y) :
    step (2*m+1) ≤ |(dot (direction z x) y.1:ℝ)| := by
  have s : m ≤ k := by omega
  have t := v.estimates h
  have d := v.direction_error h s f w.unit
  have u := perturb t.2.2.2 w s
  rw [lift_dot] at u
  have e := (abs_sub_le (dot (direction z x) y.1:ℝ) (dot x y.1:ℝ) (inner (lift x) (normal a))).trans
    (add_le_add d u)
  have c := abs_sub_abs_le_abs_sub (inner (lift x) (normal a)) (dot (direction z x) y.1:ℝ)
  rw [abs_sub_comm] at c
  have r := step_down g
  rw [step_split k 1,show step 1 = 1/2 by norm_num [step]] at e
  rw [step_split (2*m) 1,show step 1 = 1/2 by norm_num [step]] at r ⊢
  linarith only [c,e,r,t.2.1]

theorem Target.ratio (v : Target a b n p x) (h : budget a b n p x ≤ m)
    (g : 2*m+1 ≤ k) (f : Near (normalBits k) b z) (w : Near (normalBits k) a y)
    {c : Plane} (hc : dot c.1 c.1 = 1) :
    dot (direction z x) y.1 ≠ 0 ∧ |fraction y z c x| ≤ 2^(3*m+2) := by
  have e := v.denominator h g f w
  have d : 0 < |(dot (direction z x) y.1:ℝ)| := (step_pos _).trans_le e
  have u := v.direction_error (y:=c) h (show m ≤ k by omega) f hc
  have t := point_bound (v.estimates h).2.2.2 (unit_lift hc)
  rw [lift_dot] at t
  have i : (1:ℝ) ≤ 2^m := one_le_pow₀ (by norm_num)
  have p : |(dot (direction z x) c.1:ℝ)| ≤ 2^(m+1) := by
    rw [pow_succ]
    linarith only [i,t,u,step_small (k+1),
      abs_sub_abs_le_abs_sub (dot (direction z x) c.1:ℝ) (dot x c.1:ℝ)]
  refine ⟨by exact_mod_cast abs_pos.mp d,?_⟩
  have q : |(fraction y z c x:ℝ)| ≤ 2^(3*m+2) := by
    rw [fraction,Rat.cast_div,abs_div,div_le_iff₀ d]
    apply p.trans
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left e (by positivity : (0:ℝ) ≤ 2^(3*m+2)))
    rw [show 3*m+2=(m+1)+(2*m+1) by omega,pow_add _ (m+1) (2*m+1),step]
    field_simp
  exact_mod_cast q

def alpha (k : ℕ) := ((parameter k)^2-1)/((parameter k)^2+1)
def beta (k : ℕ) := 2*parameter k / ((parameter k)^2+1)

theorem tilt_margin {r : ℚ} (g : 4*m+3 ≤ k) (u : |r| ≤ 2^(3*m+2)) :
    0 < alpha k + beta k*r := by
  have p := parameter_large k
  have t : 0 < parameter k := by linarith only [p]
  have w : 4*(2:ℚ)^(3*m+2) ≤ parameter k := by
    rw [show (4:ℚ)=2^2 by norm_num,←pow_add,parameter]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have y : -(parameter k) ≤ 4*r := by linarith only [w,(abs_le.mp u).1]
  rw [alpha,beta,div_mul_eq_mul_div,←add_div]
  exact div_pos (by nlinarith only [p,mul_le_mul_of_nonneg_left y t.le]) (by positivity)

#print axioms Target.ratio
#print axioms tilt_margin
end PairedInteger.Strip.Socket
end
