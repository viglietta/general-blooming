import EffectivePlanePrecision

namespace SaddleMount.EffectivePlane
open ExplicitNormal FreeNet.BitGrid

abbrev Plane := V × ℚ

def cross (x y : V) : V :=
  (x.2.1*y.2.2 - x.2.2*y.2.1,x.2.2*y.1 - x.1*y.2.2,x.1*y.2.1 - x.2.1*y.1)

def det (a b c : Plane) := dot a.1 (cross b.1 c.1)

def rhs (a b c : Plane) : V := a.2 • cross b.1 c.1 +
    b.2 • cross c.1 a.1 + c.2 • cross a.1 b.1

def meet (a b c : Plane) : V := (det a b c)⁻¹ • rhs a b c

theorem incidence {a b c : Plane} (h : det a b c ≠ 0) :
    dot (meet a b c) a.1 = a.2 ∧ dot (meet a b c) b.1 = b.2 ∧
    dot (meet a b c) c.1 = c.2 := by
  have ha : dot (rhs a b c) a.1 = det a b c * a.2 := by
    simp [rhs,det,cross,dot]; ring
  have hb : dot (rhs a b c) b.1 = det a b c * b.2 := by
    simp [rhs,det,cross,dot]; ring
  have hc : dot (rhs a b c) c.1 = det a b c * c.2 := by
    simp [rhs,det,cross,dot]; ring
  simp only [meet,dot_scale,ha,hb,hc,inv_mul_cancel_left₀ h,and_self]

def planeBound (k : ℕ) (p : Plane) := Bound k p.1 ∧ Height k p.2

variable {k : ℕ} {a b c : Plane}

theorem Bound.sum {i j : ℕ} {x y : V} (hx : Bound i x) (hy : Bound j y) :
    Bound (i+j+1) (x+y) := by
  simp only [Bound,Prod.fst_add,Prod.snd_add,Rat.cast_add]
  exact ⟨hx.1.add hy.1,hx.2.1.add hy.2.1,hx.2.2.add hy.2.2⟩

theorem Bound.cross_height {x y : V} (hx : Bound k x) (hy : Bound k y) :
    Bound (4*k+1) (cross x y) := by
  simp only [Bound,cross,Rat.cast_sub,Rat.cast_mul]
  exact ⟨((hx.2.1.mul hy.2.2).sub (hx.2.2.mul hy.2.1)).mono (by omega),
    ((hx.2.2.mul hy.1).sub (hx.1.mul hy.2.2)).mono (by omega),
    ((hx.1.mul hy.2.1).sub (hx.2.1.mul hy.1)).mono (by omega)⟩

theorem det_height (ha : planeBound k a) (hb : planeBound k b) (hc : planeBound k c) :
    Height (15*k+5) (det a b c : ℝ) :=
  (ha.1.inner (hb.1.cross_height hc.1)).mono (by omega)

theorem meet_height (ha : planeBound k a) (hb : planeBound k b) (hc : planeBound k c) :
    Bound (30*k+10) (meet a b c) := by
  have t : Height (15*k+5) (((det a b c)⁻¹ : ℚ) : ℝ) := by
    rw [Rat.cast_inv]
    exact (det_height ha hb hc).inv
  have h := ((hb.1.cross_height hc.1).smul ha.2).sum ((hc.1.cross_height ha.1).smul hb.2)
  exact ((h.sum ((ha.1.cross_height hb.1).smul hc.2)).smul t).mono (by omega)

theorem det_lower (ha : planeBound k a) (hb : planeBound k b) (hc : planeBound k c)
    (h : det a b c ≠ 0) : step (15*k+5) ≤ |(det a b c : ℝ)| := by
  obtain ⟨p,d,hd,_,lim,eq⟩ := (det_height ha hb hc).positive
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hp : (p:ℝ) ≠ 0 := eq ▸ mul_ne_zero hd'.ne' (by exact_mod_cast h)
  have lower : (1 : ℝ) ≤ |(p:ℝ)| := by
    have h₁ : 0 < |p| := abs_pos.mpr (by exact_mod_cast hp)
    exact_mod_cast (show (1:ℤ) ≤ |p| by omega)
  apply (div_le_iff₀' (by positivity : (0:ℝ) < 2^(15*k+5))).mpr
  rw [← eq,abs_mul,abs_of_pos hd'] at lower
  exact lower.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast lim) (abs_nonneg _))

noncomputable section

def residual (p : Plane) (x : R) := inner x (lift p.1) - (p.2:ℝ)

theorem lift_cross (x y : V) :
    lift (cross x y) = ((lift x).2.1 * (lift y).2.2 - (lift x).2.2 * (lift y).2.1,
      (lift x).2.2 * (lift y).1 - (lift x).1 * (lift y).2.2,
      (lift x).1 * (lift y).2.1 - (lift x).2.1 * (lift y).1) := by
  simp [cross,lift]

theorem adjugate (a b c : Plane) (x : R) :
    (det a b c : ℝ) • x =
      inner x (lift a.1) • lift (cross b.1 c.1) +
      inner x (lift b.1) • lift (cross c.1 a.1) +
      inner x (lift c.1) • lift (cross a.1 b.1) := by
  rw [det,← lift_dot,lift_cross,lift_cross,lift_cross]
  ext <;> simp only [Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,
    inner,smul_eq_mul] <;> ring

theorem residual_formula (h : det a b c ≠ 0) (x : R) :
    (det a b c : ℝ) • (x-lift (meet a b c)) =
      residual a x • lift (cross b.1 c.1) +
      residual b x • lift (cross c.1 a.1) +
      residual c x • lift (cross a.1 b.1) := by
  obtain ⟨ha,hb,hc⟩ := incidence h
  rw [adjugate]
  have e (p : Plane) (hp : dot (meet a b c) p.1 = p.2) :
      inner (x-lift (meet a b c)) (lift p.1) = residual p x := by
    rw [residual,← hp,← lift_dot]
    simp [inner]; ring
  rw [e a ha,e b hb,e c hc]

theorem unique_meet (h : det a b c ≠ 0) {x : R}
    (ha : residual a x = 0) (hb : residual b x = 0) (hc : residual c x = 0) :
    x = lift (meet a b c) := by
  have ht := residual_formula h x
  simp only [ha,hb,hc,zero_smul,zero_add] at ht
  exact sub_eq_zero.mp ((smul_eq_zero.mp ht).resolve_left (by exact_mod_cast h))

theorem len_smul (r : ℝ) (v : R) : len (r • v) = r^2 * len v := by
  simp [len,inner]; ring

theorem len_cross {x y : V} (a : dot x x = 1) (b : dot y y = 1) :
    len (lift (cross x y)) ≤ 1 := by
  have h : dot (cross x y) (cross x y) = dot x x * dot y y - (dot x y)^2 := by
    simp [dot,cross]; ring
  rw [lift_len,h,a,b]
  push_cast
  linarith [sq_nonneg (dot x y : ℝ)]

theorem len_sum (x y z : R) : len (x+y+z) ≤ 3*(len x+len y+len z) := by
  have h₁ := nonneg (x-y)
  have h₂ := nonneg (y-z)
  have h₃ := nonneg (z-x)
  simp [len,inner] at *
  linarith only [h₁,h₂,h₃]

theorem meet_error (h : det a b c ≠ 0) (x : R) (ha : dot a.1 a.1 = 1)
    (hb : dot b.1 b.1 = 1) (hc : dot c.1 c.1 = 1)
    {ε : ℝ} (ea : (residual a x)^2 ≤ ε) (eb : (residual b x)^2 ≤ ε)
    (ec : (residual c x)^2 ≤ ε) :
    (det a b c : ℝ)^2 * err x (lift (meet a b c)) ≤ 9*ε := by
  rw [err,← len_smul,residual_formula h]
  apply (len_sum _ _ _).trans
  rw [len_smul,len_smul,len_smul]
  have ta := mul_le_of_le_one_right (sq_nonneg (residual a x)) (len_cross hb hc)
  have tb := mul_le_of_le_one_right (sq_nonneg (residual b x)) (len_cross hc ha)
  have tc := mul_le_of_le_one_right (sq_nonneg (residual c x)) (len_cross ha hb)
  linarith only [ta,tb,tc,ea,eb,ec]

end
#print axioms incidence
#print axioms unique_meet
#print axioms meet_height
#print axioms det_lower
#print axioms meet_error
end SaddleMount.EffectivePlane
