import StripSeam

namespace SaddleMount.Strip
open ExplicitNormal EffectivePlane

variable {a b c m z : Plane} {u v : ℚ}

theorem chord_col (w : u+v=1) (p : z = u • c + v • m) :
    col z = u • col c + v • col m := by
  rw [p]
  simp [col,w]

theorem chord_gap (hc : dot c.1 c.1 = 1) (hm : dot m.1 m.1 = 1)
    (w : u+v=1) (p : z = u • c + v • m) :
    gap z = u*v*distSq c.1 m.1 := by
  have h : pair (col z) (col z) = -gap z := pair_col z (col z)
  rw [chord_col w p,pair_left_add,pair_left_smul,pair_left_smul,
    pair_symm (col c),pair_symm (col m),pair_left_add,pair_left_smul,pair_left_smul,
    pair_left_add,pair_left_smul,pair_left_smul,unit_pair.mpr hc,unit_pair.mpr hm,
    pair_symm (col m)] at h
  rw [pair_dist hc hm]
  linear_combination h

theorem chord_eval (hc : dot c.1 c.1 = 1) (hm : dot m.1 m.1 = 1)
    (w : u+v=1) (p : z = u • c + v • m) :
    2 * eval z (col c) = v * distSq c.1 m.1 := by
  have h := pair_col z (col c)
  rw [pair_symm,chord_col w p,pair_left_add,pair_left_smul,pair_left_smul,
    unit_pair.mpr hc,pair_symm (col m)] at h
  rw [pair_dist hc hm]
  linear_combination 2 * h

theorem chord_update (hc : dot c.1 c.1 = 1) (hm : dot m.1 m.1 = 1)
    (w : u+v=1) (p : z = u • c + v • m) :
    update z (col c) = (v^2*distSq c.1 m.1) • col m := by
  rw [update,chord_gap hc hm w p,chord_eval hc hm w p,chord_col w p,
    smul_add,smul_smul,smul_smul,show v*distSq c.1 m.1*u = u*v*distSq c.1 m.1 by ring,
    show v*distSq c.1 m.1*v = v^2*distSq c.1 m.1 by ring,neg_smul]
  abel

theorem chord_denom (hc : dot c.1 c.1 = 1) (hm : dot m.1 m.1 = 1)
    (w : u+v=1) (p : z = u • c + v • m) :
    denom z c = v^2*distSq c.1 m.1 := by
  rw [denom,chord_update hc hm w p]
  simp [col]

theorem chord (hc : dot c.1 c.1 = 1) (hm : dot m.1 m.1 = 1)
    (ne : c.1 ≠ m.1) (hu : 0 < u) (hv : 0 < v)
    (w : u+v=1) (p : z = u • c + v • m) : 0 < gap z ∧ move z c = m := by
  have hd : 0 < distSq c.1 m.1 := positive (sub_ne_zero.mpr ne)
  have e : v^2*distSq c.1 m.1 ≠ 0 := (mul_pos (pow_pos hv 2) hd).ne'
  refine ⟨by rw [chord_gap hc hm w p]; exact mul_pos (mul_pos hu hv) hd,?_⟩
  rw [move,chord_update hc hm w p]
  simp only [plane,col,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_one,
    smul_smul,← mul_assoc,inv_mul_cancel₀ e,one_smul,one_mul]

theorem midpoint (ha : dot a.1 a.1 = 1) (hb : dot b.1 b.1 = 1)
    (hne : a.1 ≠ -b.1) :
    let z := through a b (1/2)
    0 < gap z ∧ denom z a = gap z ∧ move z a = -b := by
  intro z
  have e : dot (-b).1 (-b).1 = 1 := by simpa [dot] using hb
  have p : z = (1/2 : ℚ) • a + (1/2 : ℚ) • (-b) := by
    rw [← smul_add,← sub_eq_add_neg]
    rfl
  have w : (1/2 : ℚ) + 1/2 = 1 := by norm_num
  have h := chord ha e hne (by norm_num) (by norm_num) w p
  refine ⟨h.1,?_,h.2⟩
  rw [chord_denom ha e w p,chord_gap ha e w p,sq]

theorem midpoint_error (ha : dot a.1 a.1 = 1) (hb : dot b.1 b.1 = 1)
    (hne : a.1 ≠ -b.1) (hc : dot c.1 c.1 = 1) :
    let z := through a b (1/2)
    distSq (move z c).1 (-b.1) = gap z * distSq c.1 a.1 / denom z c := by
  intro z
  obtain ⟨hz,d,r⟩ := midpoint ha hb hne
  change distSq (move z c).1 (-b).1 = _
  change move z a = -b at r
  change 0 < gap z at hz
  change denom z a = gap z at d
  rw [← r,sensitivity hz hc ha,d]
  have e := denom_pos hz hc
  field_simp

#print axioms chord
#print axioms midpoint
#print axioms midpoint_error

end SaddleMount.Strip
