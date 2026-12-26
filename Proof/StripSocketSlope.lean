import StripSocketWindow

noncomputable section
namespace PairedInteger.Strip.Socket
open SaddleMount ExplicitNormal EffectivePlane TrianglePair.Approx TrianglePair.Approx.Quant
open SaddleMount.Strip (value)
set_option maxHeartbeats 280000

variable {m k j : ℕ} {a b c A B C : Plane} {p : Vec} {r s t : ℝ}

open SaddleMount.Strip.Source (normalBits)
open SaddleMount.Strip.Terminal (direction fraction)
variable {n Z : Plane} {x : Vec}

def slope0 (a n : Plane) (x : Vec) := inner (lift x) (normal n) / inner (lift x) (normal a)
def tangent0 (a n : Plane) (x : Vec) := n - (dot x n.1 / dot x a.1) • a

theorem numerator (v : Target a b n p x) (h : budget a b n p x ≤ m) (g : m ≤ k)
    (f : Near (normalBits k) b B) (w : Adjusted k n Z) :
    |(dot (direction B x) Z.1:ℝ) - inner (lift x) (normal n)| ≤ 2*step k := by
  have u := (v.estimates h).2.2.2
  have e := perturb u f g
  have o : inner (lift x) (normal b) = 0 := by
    have t : inner (lift x) (normal b) = weight b * (dot x b.1:ℝ) := by
      rw [←lift_dot];simp [normal,inner];ring
    rw [t,v.basis,Rat.cast_zero,mul_zero]
  rw [lift_dot,o,sub_zero] at e
  have d : |(dot B.1 Z.1:ℝ)| ≤ 2 := by
    have t := cauchy_sq (lift B.1) (lift Z.1)
    rw [lift_dot,unit_lift f.unit,one_mul,lift_len] at t
    exact (sq_le_sq.mp (t.trans (show (dot Z.1 Z.1:ℝ) ≤ 2^2 by
      rw [show (2:ℝ)^2=4 by norm_num];exact_mod_cast w.hi))).trans_eq (abs_of_pos (by norm_num))
  have q : |(dot x Z.1:ℝ) - inner (lift x) (normal n)| ≤ step k := by
    have a := (cauchy_sq (lift x) (lift Z.1-normal n)).trans
      (mul_le_mul u w.axis (nonneg _) (sq_nonneg _))
    rw [←mul_pow] at a
    have c := (sq_le_sq.mp a).trans_eq (abs_of_pos (mul_pos (by positivity) (step_pos _)))
    rw [mul_comm] at c
    rw [←lift_dot,show inner (lift x) (lift Z.1) - inner (lift x) (normal n) =
      inner (lift x) (lift Z.1 - normal n) by simp [inner];ring]
    exact c.trans (spend (by unfold normalBits;omega))
  rw [SaddleMount.Strip.Terminal.direction,dot_sub,dot_scale,Rat.cast_sub,Rat.cast_mul,sub_right_comm]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  have s := mul_le_mul e d (abs_nonneg _) (step_pos _).le
  rw [step_split,show step 1=1/2 by norm_num [step]] at s
  linarith only [s,q]

theorem projected_slope (v : Target a b n p x) (h : budget a b n p x ≤ m)
    (g : j+5*m+4 ≤ k) (f : Near (normalBits k) b B) (u : Near (normalBits k) a A)
    (w : Adjusted k n Z) {r : ℚ} (r₁ : r ≤ fraction A B Z x) (r₂ : fraction A B Z x-r ≤ 1/2^k) :
    |(r:ℝ)-slope0 a n x| ≤ step j ∧ |(r:ℝ)| ≤ 2^(3*m+3) ∧ |slope0 a n x| ≤ 2^(3*m+4) := by
  let D : ℝ := dot (direction B x) A.1
  let Q : ℝ := fraction A B Z x
  let T := inner (lift x) (normal a)
  let R := slope0 a n x
  have m₁ : m ≤ k := by omega
  obtain ⟨i,hq⟩ := adjusted_ratio v h (by omega) f u w
  have b₁ : |Q| ≤ 2^(3*m+2) := by unfold Q;exact_mod_cast hq
  have t := (v.estimates h).2.1
  have nt : T ≠ 0 := abs_pos.mp ((step_pos _).trans_le t)
  have eq : |Q*D-R*T| ≤ 2*step k := by
    change |(fraction A B Z x:ℝ) * (dot (direction B x) A.1:ℝ) -
      inner (lift x) (normal n)/T * T| ≤ _
    rw [fraction,Rat.cast_div,div_mul_cancel₀ _ (show (dot (direction B x) A.1:ℝ) ≠ 0 by exact_mod_cast i),
      div_mul_cancel₀ _ nt]
    exact numerator v h m₁ f w
  have er : |T-D| ≤ step k := by
    have a := v.direction_error h m₁ f u.unit
    have z := perturb (v.estimates h).2.2.2 u m₁
    rw [lift_dot] at z
    rw [abs_sub_comm]
    apply (abs_sub_le D (dot x A.1:ℝ) T).trans
    apply (add_le_add a z).trans_eq
    rw [step_split,show step 1=1/2 by norm_num [step]];ring
  have ok : |Q-R| ≤ step (j+1) := by
    apply le_of_mul_le_mul_right _ ((step_pos _).trans_le t)
    have e := (abs_add_le (Q*(T-D)) (Q*D-R*T)).trans (add_le_add
      (by rw [abs_mul];exact mul_le_mul b₁ er (abs_nonneg _) (by positivity) :
        |Q*(T-D)| ≤ 2^(3*m+2)*step k) eq)
    rw [show Q*(T-D)+(Q*D-R*T) = (Q-R)*T by ring,abs_mul] at e
    apply e.trans
    apply le_trans _ (mul_le_mul_of_nonneg_left t (step_pos (j+1)).le)
    rw [←step_split]
    apply le_trans _ (spend (k:=k) (m:=3*m+3) (by omega))
    have l : (2:ℝ) ≤ 2^(3*m+2) := by
      exact le_self_pow₀ (by norm_num) (by omega)
    rw [pow_succ _ (3*m+2)]
    linarith only [mul_le_mul_of_nonneg_left l (step_pos k).le]
  have r' : |(r:ℝ)-Q| ≤ step k := by
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (show (r:ℝ) ≤ Q by unfold Q;exact_mod_cast r₁))]
    unfold Q step
    have z := (Rat.cast_le (K:=ℝ)).mpr r₂
    push_cast at z
    exact z
  have s := (abs_sub_le (r:ℝ) Q R).trans (add_le_add (r'.trans (step_down (show j+1 ≤ k by omega))) ok)
  rw [step_split,show step 1=1/2 by norm_num [step]] at s
  have h₁ : |(r:ℝ)| ≤ 2^(3*m+3) := by
    have l : (1:ℝ) ≤ 2^(3*m+2) := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    linarith only [abs_sub_abs_le_abs_sub (r:ℝ) Q,r',step_small k,b₁,l]
  refine ⟨by change |(r:ℝ)-R| ≤ _;linarith only [s],h₁,?_⟩
  have l : (1:ℝ) ≤ 2^(3*m+3) := one_le_pow₀ (by norm_num)
  change |R| ≤ _
  rw [pow_succ]
  have e := abs_sub_abs_le_abs_sub R (r:ℝ)
  rw [abs_sub_comm] at e
  linarith only [h₁,e,s,step_small j,l]

#print axioms projected_slope
end PairedInteger.Strip.Socket
end
