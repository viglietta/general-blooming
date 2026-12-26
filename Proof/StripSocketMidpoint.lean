import StripSocketPhysical

namespace SaddleMount.Strip
open ExplicitNormal EffectivePlane
set_option maxHeartbeats 270000

variable {a b c d : Plane}

theorem weld_shape {u v : ℚ} (h : d = u • (c-v • (a-b))) (p : 0 < u) (q : 0 < v)
    (ha : dot a.1 a.1 = 1) (hb : dot b.1 b.1 = 1) (hc : dot c.1 c.1 = 1)
    (hd : dot d.1 d.1 = 1) (e : det a b c ≠ 0)
    (front : meet a b d = meet a b c)
    (back : ∀ s : ℚ, rear a b d s = rear a b c s) :
    Weld a b c d := by
  obtain ⟨w,y,z⟩ := Terminal.minors a b c u v
  have n := mul_ne_zero (neg_ne_zero.mpr (mul_pos p q).ne') e
  refine ⟨ha,hb,hc,hd,e,by rw [h,w]; exact mul_ne_zero p.ne' e,by rw [h,y]; exact n,
    by rw [h,z]; exact n,front,back,?_⟩
  intro x
  have r : (0:ℝ) < u := by exact_mod_cast p
  have t : (0:ℝ) < v := by exact_mod_cast q
  have hm (z : ℝ) : (u:ℝ) * z ≤ 0 ↔ z ≤ 0 :=
    ⟨fun e => nonpos_of_mul_nonpos_right e r,fun e => mul_nonpos_of_nonneg_of_nonpos r.le e⟩
  rw [h,Terminal.slack,hm]
  constructor
  · rintro ⟨e,f⟩
    exact (le_total (residual b x) (residual a x)).imp (fun z => ⟨z,e⟩) (fun z => ⟨z,f⟩)
  rintro (⟨g,s⟩|⟨g,s⟩)
  · exact ⟨s,sub_nonpos.mpr (s.trans (mul_nonneg t.le (sub_nonneg.mpr g)))⟩
  · exact ⟨(sub_nonpos.mp s).trans (mul_nonpos_of_nonneg_of_nonpos t.le (sub_nonpos.mpr g)),s⟩

theorem child_shape (a b c : Plane) (g : 0 < gap (through a b (1/2))) :
    let z := through a b (1/2)
    child a b c = (gap z / denom z c) • (c - (eval z (col c) / gap z) • (a-b)) := by
  intro z
  have r : 0 < gap z := g
  change - ((denom z c)⁻¹ • ((-gap z) • c + (2*eval z (col c)) • z)) = _
  have t : z = (1/2:ℚ) • (a-b) := rfl
  have j : (2*eval z (col c)) • z = eval z (col c) • (a-b) := by
    conv_lhs => rhs; rw [t]
    rw [smul_smul,show 2*eval z (col c)*(1/2) = eval z (col c) by ring]
  rw [j,smul_add,smul_smul,smul_smul,smul_sub _ c,smul_smul,
    show gap z / denom z c * (eval z (col c) / gap z) =
      (denom z c)⁻¹ * eval z (col c) by rw [div_eq_mul_inv,div_eq_mul_inv];field_simp,
    show (denom z c)⁻¹ * -gap z = -(gap z / denom z c) by ring,neg_smul]
  abel

theorem child_weld (ha : dot a.1 a.1 = 1) (hb : dot b.1 b.1 = 1)
    (hne : a.1 ≠ -b.1) (hc : dot c.1 c.1 = 1) (h : det a b c ≠ 0) :
    Weld a b c (child a b c) := by
  obtain ⟨_,f,r⟩ := child_seam ha hb hne hc h
  have z := (midpoint ha hb hne).1
  have q := denom_pos z hc
  have t : 0 < eval (through a b (1/2)) (col c) := by
    rw [denom_eq] at q
    unfold gap at z
    change 0 < 1 - dot c.1 _
    linarith only [z,q]
  exact weld_shape (child_shape a b c z) (div_pos z q) (div_pos t z) ha hb hc
    (child_unit ha hb hne hc) h f r

#print axioms child_weld
end SaddleMount.Strip
