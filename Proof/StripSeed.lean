import StripTrace

namespace SaddleMount.Strip
open ExplicitNormal EffectivePlane

def fresh (r : ℚ) (a n : Plane) : Plane :=
  ((r^2-1)/(r^2+1)) • a + (2*r/(r^2+1)) • n

def span (r : ℚ) : ℚ := 2*r/(r^2-1)

variable {r : ℚ} {a n : Plane}

theorem fresh_unit (r : ℚ) (ha : dot a.1 a.1 = 1) (hn : dot n.1 n.1 = 1)
    (hp : dot n.1 a.1 = 0) :
    dot (fresh r a n).1 (fresh r a n).1 = 1 := by
  have h : 0 < r^2 + 1 := by positivity
  rw [fresh,Prod.fst_add,Prod.smul_fst,Prod.smul_fst,spread,dot_scale,
    dot_comm n.1,dot_scale,hn,dot_scale,dot_comm a.1,dot_scale,hp,
    dot_scale,dot_comm a.1,dot_scale,ha]
  field_simp
  ring

theorem fresh_dist (r : ℚ) (ha : dot a.1 a.1 = 1) (hn : dot n.1 n.1 = 1)
    (hp : dot n.1 a.1 = 0) :
    distSq (fresh r a n).1 a.1 = 4/(r^2+1) := by
  have h : 0 < r^2 + 1 := by positivity
  rw [← denom_dist (fresh_unit r ha hn hp) a,denom_eq,ha,fresh,Prod.fst_add,
    Prod.smul_fst,Prod.smul_fst,dot_add,dot_scale,dot_scale,ha,hp]
  field_simp
  ring

theorem fresh_ne (r : ℚ) (ha : dot a.1 a.1 = 1) (hn : dot n.1 n.1 = 1)
    (hp : dot n.1 a.1 = 0) : (fresh r a n).1 ≠ a.1 := by
  intro e
  have h := fresh_dist r ha hn hp
  rw [e,distSq,sub_self,show dot 0 0 = 0 by simp [dot]] at h
  exact (show 0 < 4/(r^2+1) by positivity).ne h

theorem fresh_tangent (r : ℚ) (ha : dot a.1 a.1 = 1) (hn : dot n.1 n.1 = 1)
    (hp : dot n.1 a.1 = 0) : tangent a (fresh r a n) = (r/2) • n := by
  have h : 0 < r^2 + 1 := by positivity
  have minus (t : ℚ) : t • a - a = (t-1) • a := by rw [sub_smul,one_smul]
  rw [tangent,invert,fresh_dist r ha hn hp,fresh,add_sub_right_comm,
    minus,smul_add,smul_smul,smul_smul]
  rw [show (4/(r^2+1))⁻¹ * ((r^2-1)/(r^2+1)-1) = -(1/2:ℚ) by field_simp; ring,
    show (4/(r^2+1))⁻¹ * (2*r/(r^2+1)) = r/2 by field_simp; ring,neg_smul]
  abel

theorem span_bounds (hr : 2 ≤ r) : 2/r < span r ∧ span r ≤ 4/r := by
  have h : 0 < r^2-1 := by nlinarith
  have u : 0 < r := by linarith
  rw [span,div_lt_div_iff₀ u h,div_le_div_iff₀ h u]
  constructor <;> nlinarith

theorem span_pos (hr : 2 ≤ r) : 0 < span r :=
  (div_pos (by norm_num) (by linarith)).trans (span_bounds hr).1

theorem span_identity (hr : 2 ≤ r) :
    span r * ((r/2)^2 - 1/4) = r/2 := by
  have h : 0 < r^2-1 := by nlinarith
  rw [span]
  field_simp
  ring

theorem fresh_shift (hr : 2 ≤ r) (ha : dot a.1 a.1 = 1) (hn : dot n.1 n.1 = 1)
    (hp : dot n.1 a.1 = 0) {p q : V} {t : ℚ}
    (h₁ : dot p a.1 = a.2) (h₂ : dot p (fresh r a n).1 = (fresh r a n).2)
    (h₃ : dot q a.1 = a.2-t*span r^2) (h₄ : dot q (fresh r a n).1 = (fresh r a n).2) :
    dot (q-p) n.1 = t * span r := by
  have h := rear_shift ha (fresh_unit r ha hn hp) (fresh_ne r ha hn hp) h₁ h₂ h₃ h₄
  dsimp only at h
  rw [fresh_tangent r ha hn hp,Prod.smul_fst,dot_comm,dot_scale,dot_comm n.1,
    dot_scale,dot_comm n.1,dot_scale,hn] at h
  apply mul_left_cancel₀ (show r/2 ≠ 0 by linarith)
  linarith only [h,congrArg (fun z => t * span r * z) (span_identity hr)]

#print axioms fresh_tangent
#print axioms fresh_shift

end SaddleMount.Strip
