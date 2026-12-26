import StripQuadratic

namespace SaddleMount.Strip
open ExplicitNormal EffectivePlane

def invert (a c : Plane) : Plane := (distSq c.1 a.1)⁻¹ • (c - a)

def child (a b c : Plane) : Plane := -move (through a b (1/2)) c

def affine (a b p : Plane) : Plane :=
  let k := a - through a b (1/2)
  p - ((2 * dot p.1 k.1 + 1) / dot k.1 k.1) • k

theorem affine_normal (a b p : Plane) :
    let k := (a-through a b (1/2)).1
    (affine a b p).1 = reflect k p.1 - (dot k k)⁻¹ • k := by
  intro k
  change p.1 - ((2 * dot p.1 k + 1) / dot k k) • k = _
  rw [reflect,add_div,add_smul,one_div]
  abel

theorem affine_dist {a b : Plane} (hne : a.1 ≠ -b.1) (p q : Plane) :
    distSq (affine a b p).1 (affine a b q).1 = distSq p.1 q.1 := by
  have hk : (a-through a b (1/2)).1 ≠ 0 := by
    simp only [through,Prod.fst_sub,Prod.smul_fst]
    intro h
    have e := congrArg (fun v : V => (2:ℚ) • v) h
    simp only [smul_sub,smul_smul,show (2:ℚ)*(1/2)=1 by norm_num,one_smul,
      smul_zero,two_smul] at e
    apply hne
    apply eq_neg_of_add_eq_zero_left
    exact (show a.1+b.1 = a.1+a.1-(a.1-b.1) by abel).trans e
  rw [affine_normal,affine_normal,distSq,sub_sub_sub_cancel_right]
  exact reflect_dist hk _ _

theorem affine_formula {x k y : Plane} {D : ℚ}
    (hk : dot k.1 k.1 ≠ 0) (hx : dot x.1 x.1 ≠ 0)
    (hy : dot y.1 y.1 = dot k.1 k.1 * dot x.1 x.1 / D)
    (h : D • y = dot k.1 k.1 • x + (dot k.1 k.1-D) • k)
    (hp : D = dot k.1 k.1 + 2 * dot x.1 k.1 + dot x.1 x.1) :
    let p := (dot x.1 x.1)⁻¹ • x
    (dot y.1 y.1)⁻¹ • y = p - ((2 * dot p.1 k.1 + 1) / dot k.1 k.1) • k := by
  dsimp only [Prod.smul_fst]
  rw [hy,inv_div,div_eq_inv_mul,mul_smul,h,smul_add,smul_smul,smul_smul,dot_scale]
  rw [show (dot k.1 k.1 * dot x.1 x.1)⁻¹ * dot k.1 k.1 = (dot x.1 x.1)⁻¹ by
    field_simp]
  rw [show (dot k.1 k.1 * dot x.1 x.1)⁻¹ * (dot k.1 k.1-D) =
      -((2 * ((dot x.1 x.1)⁻¹ * dot x.1 k.1) + 1)/dot k.1 k.1) by
        rw [hp]
        field_simp
        ring, neg_smul,sub_eq_add_neg]

variable {a b c : Plane}

theorem child_unit (ha : dot a.1 a.1 = 1) (hb : dot b.1 b.1 = 1)
    (hne : a.1 ≠ -b.1) (hc : dot c.1 c.1 = 1) :
    dot (child a b c).1 (child a b c).1 = 1 := by
  simpa [child,dot] using move_unit (midpoint ha hb hne).1 hc

theorem child_dist (ha : dot a.1 a.1 = 1) (hb : dot b.1 b.1 = 1)
    (hne : a.1 ≠ -b.1) (hc : dot c.1 c.1 = 1) :
    let z := through a b (1/2)
    distSq (child a b c).1 b.1 = gap z * distSq c.1 a.1 / denom z c := by
  intro z
  rw [← midpoint_error ha hb hne hc,distSq,distSq]
  change dot (-(move z c).1-b.1) (-(move z c).1-b.1) = _
  rw [show -(move z c).1-b.1 = -((move z c).1- -b.1) by abel]
  exact show dot (-((move z c).1- -b.1)) (-((move z c).1- -b.1)) = _ from
    (show ∀ v : V, dot (-v) (-v) = dot v v by intro v; simp [dot]) _

theorem inversion (ha : dot a.1 a.1 = 1) (hb : dot b.1 b.1 = 1)
    (hne : a.1 ≠ -b.1) (hc : dot c.1 c.1 = 1) (hca : c.1 ≠ a.1) :
    (child a b c).1 ≠ b.1 ∧ invert b (child a b c) = affine a b (invert a c) := by
  let z := through a b (1/2)
  let k := a-z
  obtain ⟨hz,e,_⟩ := midpoint ha hb hne
  change 0 < gap z at hz
  change denom z a = gap z at e
  have hk : dot k.1 k.1 = gap z := (denom_dist ha z).symm.trans e
  have hD := denom_pos hz hc
  have hu : 0 < distSq c.1 a.1 := positive (sub_ne_zero.mpr hca)
  have hy := child_dist ha hb hne hc
  have hp : denom z c = dot k.1 k.1 + 2 * dot (c-a).1 k.1 + dot (c-a).1 (c-a).1 := by
    rw [denom_dist hc,distSq,← spread]
    change dot (c.1-z.1) (c.1-z.1) = dot (c.1-a.1+(a.1-z.1)) (c.1-a.1+(a.1-z.1))
    rw [sub_add_sub_cancel]
  constructor
  · intro h
    have ne : 0 < distSq (child a b c).1 b.1 := lt_of_lt_of_eq (div_pos (mul_pos hz hu) hD) hy.symm
    rw [h,distSq,sub_self] at ne
    norm_num [dot] at ne
  · refine affine_formula (y:=child a b c-b) (x:=c-a) (k:=k)
      (hk.trans_ne hz.ne') hu.ne' ?_ ?_ hp
    · rw [hk]
      exact hy
    · rw [hk]
      exact midpoint_delta ha hb hne hc

#print axioms affine_dist
#print axioms inversion

end SaddleMount.Strip
