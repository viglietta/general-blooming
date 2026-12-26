import StripInversion

namespace SaddleMount.Strip
open ExplicitNormal EffectivePlane

def tangent (a c : Plane) : Plane := invert a c + (1/2:ℚ) • a

def pole (a b : Plane) : Plane := a - through a b (1/2)

def rotatePlane (a b p : Plane) : Plane :=
  let k := pole a b
  p - (2 * dot p.1 k.1 / dot k.1 k.1) • k

def drift (a b : Plane) : Plane :=
  let k := pole a b
  b - (dot k.1 k.1)⁻¹ • k

variable {a b c : Plane}

theorem pole_eq (a b : Plane) : pole a b = (1/2:ℚ) • (a+b) := by
  unfold pole through
  rw [smul_add,smul_sub]
  have h : a = (1/2:ℚ) • a + (1/2:ℚ) • a := by rw [← add_smul]; norm_num
  conv => lhs; lhs; rw [h]
  abel

theorem pole_facts (ha : dot a.1 a.1 = 1) (hb : dot b.1 b.1 = 1) :
    let k := (pole a b).1
    let g := gap (through a b (1/2))
    dot k k = g ∧ dot a.1 k = g ∧ dot b.1 k = g ∧ 4*(1-g) = distSq a.1 b.1 := by
  intro k g
  have hd : dot k k = g := (denom_dist ha _).symm.trans
    (by unfold g; rw [chord_denom ha (m:=-b) (by simpa [dot] using hb)
      (u:=1/2) (v:=1/2) (by norm_num)
      (by rw [← smul_add,← sub_eq_add_neg]; rfl),
        chord_gap ha (m:=-b) (by simpa [dot] using hb)
      (u:=1/2) (v:=1/2) (by norm_num)
      (by rw [← smul_add,← sub_eq_add_neg]; rfl),sq])
  have hk : k = (1/2:ℚ) • (a.1+b.1) := by rw [show k = (pole a b).1 by rfl,pole_eq]; rfl
  rw [← hd,hk,dot_scale,dot_comm (a.1+b.1),dot_scale,dot_comm a.1 (_ • _),
    dot_comm b.1 (_ • _),dot_scale,dot_scale,dot_add,dot_add,dot_add,
    dot_comm a.1 (a.1+b.1),dot_comm b.1 (a.1+b.1),dot_add,dot_add,
    ha,hb,dot_comm b.1 a.1,pair_dist ha hb,pair]
  simp only [col]
  refine ⟨trivial,?_,?_,?_⟩ <;> ring

theorem tangent_perp (ha : dot a.1 a.1 = 1) (hc : dot c.1 c.1 = 1)
    (ne : c.1 ≠ a.1) : dot (tangent a c).1 a.1 = 0 := by
  have d : 0 < distSq c.1 a.1 := positive (sub_ne_zero.mpr ne)
  have e := pair_dist hc ha
  simp only [pair,col] at e
  simp only [tangent,invert,Prod.smul_fst,Prod.fst_add,Prod.fst_sub,dot_add,dot_scale,
    dot_sub,ha]
  field_simp
  linarith

theorem affine_shift (ha : dot a.1 a.1 = 1) (hb : dot b.1 b.1 = 1) (p : Plane)
    (hne : a.1 ≠ -b.1) :
    affine a b p + (1/2:ℚ) • b =
      rotatePlane a b (p + (1/2:ℚ) • a) + drift a b := by
  let k := pole a b
  have hk : dot a.1 k.1 = dot k.1 k.1 :=
    (pole_facts ha hb).2.1.trans (pole_facts ha hb).1.symm
  have h : dot k.1 k.1 ≠ 0 :=
    (pole_facts ha hb).1.trans_ne (midpoint ha hb hne).1.ne'
  change p - ((2 * dot p.1 k.1 + 1) / dot k.1 k.1) • k + (1/2:ℚ) • b =
    p + (1/2:ℚ) • a - (2 * dot (p.1 + (1/2:ℚ) • a.1) k.1 / dot k.1 k.1) • k +
      (b - (dot k.1 k.1)⁻¹ • k)
  rw [dot_add,dot_scale,hk,
    show 2 * (dot p.1 k.1 + 1/2 * dot k.1 k.1) / dot k.1 k.1 =
      2 * dot p.1 k.1 / dot k.1 k.1 + 1 by field_simp,
    add_div,one_div,add_smul,add_smul,one_smul]
  have ek : k = (1/2:ℚ) • a + (1/2:ℚ) • b := by unfold k; rw [pole_eq,smul_add]
  have eb : b = (1/2:ℚ) • b + (1/2:ℚ) • b := by rw [← add_smul]; norm_num
  calc
    _ = p + (1/2:ℚ) • a - (2 * dot p.1 k.1 / dot k.1 k.1) • k -
        ((1/2:ℚ) • a + (1/2:ℚ) • b) + ((1/2:ℚ) • b + (1/2:ℚ) • b) -
        (dot k.1 k.1)⁻¹ • k := by abel
    _ = _ := by rw [← ek,← eb]; abel

theorem tangent_child (ha : dot a.1 a.1 = 1) (hb : dot b.1 b.1 = 1)
    (hne : a.1 ≠ -b.1) (hc : dot c.1 c.1 = 1) (hca : c.1 ≠ a.1) :
    tangent b (child a b c) = rotatePlane a b (tangent a c) + drift a b := by
  rw [tangent,(inversion ha hb hne hc hca).2]
  exact affine_shift ha hb _ hne

theorem drift_sq (ha : dot a.1 a.1 = 1) (hb : dot b.1 b.1 = 1)
    (hne : a.1 ≠ -b.1) :
    let g := gap (through a b (1/2))
    dot (drift a b).1 (drift a b).1 = (1-g)/g := by
  let k := (pole a b).1
  intro g
  have hk : dot k k = g := (pole_facts ha hb).1
  have e : dot b.1 k = g := (pole_facts ha hb).2.2.1
  have h : 0 < g := (midpoint ha hb hne).1
  change dot (b.1-(dot k k)⁻¹ • k) (b.1-(dot k k)⁻¹ • k) = _
  rw [hk,dot_sub,dot_comm b.1 _,dot_sub,dot_scale,dot_comm k b.1,e,
    dot_scale,dot_comm k _,dot_sub,dot_scale,e,hk,hb]
  field_simp
  ring

#print axioms tangent_child
#print axioms drift_sq
#print axioms tangent_perp

end SaddleMount.Strip
