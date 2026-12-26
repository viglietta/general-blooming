import StripSocketTime

noncomputable section
namespace PairedInteger.Strip.Socket
open SaddleMount ExplicitNormal EffectivePlane TrianglePair.Approx TrianglePair.Approx.Quant
open SaddleMount.Strip (value)
open SaddleMount.Strip.Source (normalBits rootPlane tangentPlane offset_accurate)
set_option maxHeartbeats 250000

def extent (p : Vec) := (qcode (dot p p)).length
def inverse (r : ℚ) := (qcode (1/|r|)).length
def within (m : ℕ) (p : Vec) := len (lift p) ≤ ((2:ℝ)^m)^2
def safe (m : ℕ) (r : ℚ) := step m ≤ |(r:ℝ)|
def weight (a : Plane) := (Real.sqrt (len (lift a.1)))⁻¹
def normal (a : Plane) := weight a • lift a.1

variable {m k : ℕ} {a b n : Plane} {p x : Vec}

theorem upper (h : extent p ≤ m) : within m p := by
  have w := SaddleMount.Strip.Terminal.length_cap (dot p p)
  have v : (dot p p:ℝ) ≤ 2^extent p := by exact_mod_cast w
  rw [within,lift_len]
  apply v.trans
  rw [←pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem lower {r : ℚ} (h : inverse r ≤ m) (hr : r ≠ 0) : safe m r := by
  have z := SaddleMount.Strip.Terminal.length_cap (1/|r|)
  have w : (1:ℝ)/|(r:ℝ)| ≤ 2^inverse r := by exact_mod_cast z
  have p : 0 < |(r:ℝ)| := by exact_mod_cast abs_pos.mpr hr
  rw [div_le_iff₀ p] at w
  apply (step_down h).trans
  rw [step,div_le_iff₀' (by positivity)]
  exact w

theorem weight_pos (ha : a.1 ≠ 0) : 0 < weight a := by
  rw [weight,lift_len]
  exact inv_pos.mpr (Real.sqrt_pos_of_pos (by exact_mod_cast positive ha))

theorem normalized (ha : a.1 ≠ 0) : len (normal a) = 1 := by
  have p : 0 < len (lift a.1) := by rw [lift_len];exact_mod_cast positive ha
  rw [normal,len_smul,weight,inv_pow,Real.sq_sqrt p.le,inv_mul_cancel₀ p.ne']

theorem weight_lower (ha : a.1 ≠ 0) (h : within m a.1) : step m ≤ weight a := by
  have p : 0 < len (lift a.1) := by rw [lift_len];exact_mod_cast positive ha
  rw [step,weight,←one_div]
  exact one_div_le_one_div_of_le (Real.sqrt_pos_of_pos p)
    ((Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq (by positivity)))

theorem plane_point (h : value p a = 0) : inner (lift p) (normal a) = weight a * (a.2:ℝ) := by
  rw [← sub_eq_zero.mp h,← lift_dot]
  simp [normal,inner]; ring

theorem point_bound {v : R} (h : within m p) (hv : len v = 1) :
    |inner (lift p) v| ≤ 2^m := by
  have q := cauchy_sq (lift p) v
  rw [hv,mul_one] at q
  exact (sq_le_sq.mp (q.trans h)).trans_eq (abs_of_pos (by positivity))

theorem normal_det (a b n : Plane) :
    triple (normal a) (normal b) (normal n) =
      weight a * weight b * weight n * (det a b n:ℝ) := by
  rw [←triple_det]
  simp [normal,triple,crossR,inner]
  ring

theorem safe_triple (ha : a.1 ≠ 0) (hb : b.1 ≠ 0) (hn : n.1 ≠ 0)
    (a' : within m a.1) (b' : within m b.1) (n' : within m n.1)
    (h : safe m (det a b n)) :
    step (4*m) ≤ |triple (normal a) (normal b) (normal n)| := by
  rw [normal_det,abs_mul,abs_of_pos (mul_pos (mul_pos (weight_pos ha) (weight_pos hb))
    (weight_pos hn)),show 4*m=m+m+m+m by omega,step_split (m+m+m) m,step_split (m+m) m,step_split]
  have u := weight_lower ha a'
  have v := weight_lower hb b'
  have w := weight_lower hn n'
  have t := step_pos m
  exact mul_le_mul (mul_le_mul (mul_le_mul u v t.le (weight_pos ha).le) w t.le
    (mul_pos (weight_pos ha) (weight_pos hb)).le) h t.le
    (mul_pos (mul_pos (weight_pos ha) (weight_pos hb)) (weight_pos hn)).le

theorem safe_depth (ha : a.1 ≠ 0) (a' : within m a.1) (h : safe m (dot x a.1)) :
    step (2*m) ≤ |inner (lift x) (normal a)| := by
  have e : inner (lift x) (normal a) = weight a * (dot x a.1:ℝ) := by
    rw [←lift_dot];simp [normal,inner]; ring
  rw [e,abs_mul,abs_of_pos (weight_pos ha),show 2*m=m+m by omega,step_split]
  exact mul_le_mul (weight_lower ha a') h (step_pos _).le (weight_pos ha).le

def budget (a b n : Plane) (p x : Vec) :=
  extent a.1 + extent b.1 + extent n.1 + extent p + extent x +
  inverse (det a b n) + inverse (dot x a.1)

structure Target (a b n : Plane) (p x : Vec) : Prop where
  across : det a b n ≠ 0
  foot : value p a = 0
  child : value p b = 0
  lateral : value p n = 0
  angle : dot a.1 n.1 = 0
  basis : dot x b.1 = 0
  away : dot x a.1 < 0

theorem Target.raw (v : Target a b n p x) : a.1 ≠ 0 ∧ b.1 ≠ 0 ∧ n.1 ≠ 0 := by
  have f := v.across
  refine ⟨?_,?_,?_⟩ <;> intro h <;> apply f <;> simp [det,h,cross,dot]

theorem Target.estimates (v : Target a b n p x) (h : budget a b n p x ≤ m) :
    step (4*m) ≤ |triple (normal a) (normal b) (normal n)| ∧
    step (2*m) ≤ |inner (lift x) (normal a)| ∧
    within m p ∧ within m x := by
  obtain ⟨i,j,k⟩ := v.raw
  unfold budget at h
  exact ⟨safe_triple i j k (upper (by omega)) (upper (by omega)) (upper (by omega))
    (lower (by omega) v.across),safe_depth i (upper (by omega)) (lower (by omega) v.away.ne),
    upper (by omega),upper (by omega)⟩

#print axioms Target.estimates
#print axioms safe_triple
#print axioms safe_depth
end PairedInteger.Strip.Socket
end
