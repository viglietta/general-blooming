import StripSocketSlope

noncomputable section
namespace PairedInteger.Strip.Socket
open SaddleMount ExplicitNormal EffectivePlane TrianglePair.Approx TrianglePair.Approx.Quant
open SaddleMount.Strip (value)
set_option maxHeartbeats 280000

variable {m k j : ℕ} {a b c A B C : Plane} {p : Vec} {r s t : ℝ}

open SaddleMount.Strip.Source (normalBits)
open SaddleMount.Strip.Terminal (direction fraction)
variable {n Z : Plane} {x : Vec}

theorem slope_scale (v : Target a b n p x) :
    weight n * (↑(dot x n.1 / dot x a.1):ℝ) = slope0 a n x * weight a := by
  have e (a : Plane) : inner (lift x) (normal a) = weight a * (dot x a.1:ℝ) := by
    rw [←lift_dot];simp [normal,inner];ring
  have f := weight_pos v.raw.1
  rw [slope0,e,e,Rat.cast_div]
  have z : (dot x a.1:ℝ) ≠ 0 := by exact_mod_cast v.away.ne
  field_simp

theorem tangent_normal (v : Target a b n p x) :
    weight n • lift (tangent0 a n x).1 = normal n - slope0 a n x • normal a := by
  have e : lift (tangent0 a n x).1 =
      lift n.1 - (↑(dot x n.1 / dot x a.1):ℝ) • lift a.1 := by
    ext <;> simp [lift,tangent0]
  rw [e,smul_sub,smul_smul,slope_scale v,mul_smul];rfl

theorem tangent_level (v : Target a b n p x) :
    weight n * ((tangent0 a n x).2:ℝ) =
      weight n*(n.2:ℝ)-slope0 a n x * (weight a*(a.2:ℝ)) := by
  rw [tangent0,Prod.snd_sub,Prod.smul_snd,smul_eq_mul,Rat.cast_sub,Rat.cast_mul,
    mul_sub,←mul_assoc,slope_scale v,mul_assoc]

theorem slope_size {x y : R} (h : len x ≤ 4) (g : len y = 1) (s : ℝ) (u : |s| ≤ 2^m) :
    len (x - s • y) ≤ ((2:ℝ)^(m+2))^2 := by
  have e : s^2 ≤ ((2:ℝ)^m)^2 := sq_le_sq.mpr (u.trans (le_abs_self _))
  have t := triangle x (0:R) (s • y)
  rw [err,err,sub_zero,err,zero_sub,show len (-(s • y)) = len (s • y) by simp [len,inner],
    len_smul,g] at t
  rw [pow_add]
  have p : (1:ℝ) ≤ (2^m)^2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
  linarith only [h,e,t,p]

theorem slope_axis {y Y z Z : R}
    (hy : len y = 1) (h : err Z z ≤ step (j+2)^2) (e : err Y y ≤ step k^2)
    (d : |r-s| ≤ step (j+2)) (u : |r| ≤ 2^m) (g : j+2+m ≤ k) :
    err (Z-r • Y) (z-s • y) ≤ step j ^ 2 := by
  have w : len ((-r) • (Y-y)) ≤ step (j+2)^2 := by
    rw [len_smul,neg_sq]
    apply (mul_le_mul_of_nonneg_left e (sq_nonneg _)).trans
    rw [←mul_pow,←sq_abs,abs_mul,abs_of_pos (step_pos _),mul_comm]
    exact pow_le_pow_left₀ (mul_nonneg (step_pos _).le (abs_nonneg _))
      ((mul_le_mul_of_nonneg_left u (step_pos _).le).trans (spend g)) _
  have l : len ((s-r) • y) ≤ step (j+2)^2 := by
    rw [len_smul,hy,mul_one,←sq_abs,abs_sub_comm]
    exact pow_le_pow_left₀ (abs_nonneg _) d _
  have t := len_sum (Z-z) ((-r) • (Y-y)) ((s-r) • y)
  rw [err,show (Z-r • Y)-(z-s • y) = (Z-z) + (-r) • (Y-y) + (s-r) • y by module]
  rw [err] at h
  rw [step_split j 2,show step 2=1/4 by norm_num [step]] at h l w
  linarith only [h,l,w,t,sq_nonneg (step j)]

theorem slope_offset {y Y z Z : ℝ}
    (hy : |y| ≤ 2^m) (h : |Z-z| ≤ step (j+2)) (e : |Y-y| ≤ step k)
    (d : |r-s| ≤ step (j+m+2)) (u : |r| ≤ 2^(3*m+3)) (g : j+2+(3*m+3) ≤ k) :
    |(Z-r*Y) - (z-s*y)| ≤ step j := by
  have t : |r*(Y-y)| ≤ step (j+2) := by
    rw [abs_mul,mul_comm]
    exact (mul_le_mul e u (abs_nonneg _) (step_pos _).le).trans (spend g)
  have w : |(r-s)*y| ≤ step (j+2) := by
    rw [abs_mul]
    exact (mul_le_mul d hy (abs_nonneg _) (step_pos _).le).trans (spend (by omega))
  rw [show (Z-r*Y) - (z-s*y) = (Z-z)-r*(Y-y)-(r-s)*y by ring]
  apply (abs_sub _ _).trans
  apply (add_le_add ((abs_sub _ _).trans (add_le_add h t)) w).trans
  rw [step_split,show step 2=1/4 by norm_num [step]]
  linarith only [step_pos j]

theorem terminal_fit (v : Target a b n p x) (h : budget a b n p x ≤ m)
    (g : j+6*m+6 ≤ k) (f : Near (normalBits k) b B) (u : Near (normalBits k) a A)
    (w : Adjusted k n Z) {r : ℚ} (r₁ : r ≤ fraction A B Z x) (r₂ : fraction A B Z x-r ≤ 1/2^k) :
    RowFit (3*m+6) j (tangent0 a n x) (Z-r • A) (weight n) := by
  obtain ⟨d,l,z⟩ := projected_slope v h (j:=j+m+2) (by omega) f u w r₁ r₂
  have q : lift (Z-r • A).1 = lift Z.1 - (r:ℝ) • lift A.1 := by ext <;> simp [lift]
  have era := normalized v.raw.1
  have ern := normalized v.raw.2.2
  have y := point_bound (v.estimates h).2.2.1 era
  rw [plane_point v.foot] at y
  have hZ : len (lift Z.1) ≤ 4 := by rw [lift_len];exact_mod_cast w.hi
  refine ⟨weight_lower v.raw.2.2 (upper (by unfold budget at h;omega)),?_,?_,?_,?_⟩
  · rw [tangent_normal v]
    exact slope_size (ern.trans_le (by norm_num)) era _ z
  · rw [within,q]
    exact slope_size hZ (unit_lift u.unit) _ (l.trans
      (pow_le_pow_right₀ (by norm_num) (show 3*m+3 ≤ 3*m+4 by omega)))
  · rw [q,tangent_normal v]
    exact slope_axis era (w.axis.trans (step2_down (by unfold normalBits;omega))) u.axis
      (d.trans (step_down (by omega))) l (by unfold normalBits;omega)
  · rw [tangent_level v,Prod.snd_sub,Prod.smul_snd,smul_eq_mul,Rat.cast_sub,Rat.cast_mul]
    exact slope_offset y (w.offset.trans (step_down (by unfold normalBits;omega))) u.offset d l
      (by unfold normalBits;omega)

#print axioms terminal_fit
end PairedInteger.Strip.Socket
end
