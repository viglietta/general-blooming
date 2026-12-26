import StripTangent

namespace SaddleMount.Strip
open ExplicitNormal EffectivePlane

variable {a b c : Plane}

theorem pole_ne (ha : dot a.1 a.1 = 1) (hb : dot b.1 b.1 = 1)
    (hne : a.1 ≠ -b.1) : (pole a b).1 ≠ 0 := by
  have h : dot (pole a b).1 (pole a b).1 > 0 :=
    (pole_facts ha hb).1.symm ▸ (midpoint ha hb hne).1
  intro e
  rw [e] at h
  norm_num [dot] at h

theorem rotatePlane_normal (a b c : Plane) :
    (rotatePlane a b c).1 = reflect (pole a b).1 c.1 := rfl

theorem reflect_half {v : V} (hv : v ≠ 0) (x : V) :
    reflect ((1/2:ℚ) • v) x = reflect v x := by
  have h := positive hv
  rw [reflect,reflect,dot_comm x, dot_scale,dot_comm v x,dot_scale,dot_comm v,
    dot_scale,smul_smul]
  congr 2
  field_simp

theorem sum_ne {x y : V} (h : x ≠ -y) : x+y ≠ 0 := fun e => h (eq_neg_of_add_eq_zero_left e)

theorem rotatePlane_tangent (hne : a.1 ≠ -b.1) (hc : dot c.1 a.1 = 0) :
    (rotatePlane a b c).1 = rotate a.1 b.1 c.1 := by
  rw [rotatePlane_normal,pole_eq,rotate,reflect_fixed hc]
  exact reflect_half (sum_ne hne) c.1

theorem nn (v : V) : 0 ≤ dot v v := by
  by_cases h : v = 0
  · simp [h,dot]
  · exact (positive h).le

theorem add_error {x y : V} {m ε : ℚ} (hm : 0 ≤ m)
    (hx : dot x x ≤ m^2*ε) (hy : dot y y ≤ ε) :
    dot (x+y) (x+y) ≤ (m+1)^2*ε := by
  rcases eq_or_lt_of_le hm with h|h
  · have e : x = 0 := by
      by_contra ne
      rw [← h] at hx
      norm_num at hx
      exact (positive ne).not_ge hx
    simpa [e,← h] using hy
  have u := nn (x-m • y)
  rw [dot_sub,dot_comm x (x-m • y),dot_sub,dot_scale,dot_scale,
    dot_comm y (x-m • y),dot_sub,dot_scale,dot_comm y x] at u
  have s : 2 * dot x y ≤ 2*m*ε := by
    apply le_of_mul_le_mul_left _ h
    linarith only [u,hx,mul_le_mul_of_nonneg_left hy (sq_nonneg m)]
  rw [spread]
  linarith only [hx,hy,s]

def path : List Plane → Plane → Plane → Plane
  | [], _, c => c
  | b::bs, a, c => path bs b (child a b c)

def parallel : List Plane → Plane → V → V
  | [], _, v => v
  | b::bs, a, v => parallel bs b (rotate a.1 b.1 v)

def last : List Plane → Plane → Plane
  | [], a => a
  | b::bs, _ => last bs b

def bends (ε : ℚ) : List Plane → Plane → Prop
  | [], _ => True
  | b::bs, a =>
    let g := gap (through a b (1/2))
    dot b.1 b.1 = 1 ∧ a.1 ≠ -b.1 ∧ (1-g)/g ≤ ε ∧ bends ε bs b

theorem rotate_rel {a b : Plane} (hne : a.1 ≠ -b.1) {x v : V}
    (hx : dot x a.1 = 0) (hv : dot v a.1 = 0) :
    distSq (rotate a.1 b.1 x) (rotate a.1 b.1 v) = distSq x v := by
  rw [rotate,rotate,reflect_fixed hx,reflect_fixed hv]
  exact reflect_dist (sum_ne hne) _ _

theorem path_induction (bs : List Plane) {ε m : ℚ} (hm : 0 ≤ m)
    (ha : dot a.1 a.1 = 1) (hc : dot c.1 c.1 = 1) (hca : c.1 ≠ a.1)
    (hbs : bends ε bs a)
    {p : V} (hp : dot p a.1 = 0) (h : distSq (tangent a c).1 p ≤ m^2 * ε) :
    let v := path bs a c
    let w := last bs a
    dot v.1 v.1 = 1 ∧ v.1 ≠ w.1 ∧
      distSq (tangent w v).1 (parallel bs a p) ≤ (m+bs.length)^2 * ε := by
  induction bs generalizing m a c p with
  | nil => simpa [path,last,parallel] using And.intro hc (And.intro hca h)
  | cons b bs ih =>
    obtain ⟨hb,ne,hd,rest⟩ := hbs
    have hs : dot (rotate a.1 b.1 p) b.1 = 0 := by
      have rel := rotate_inner (unit_ne ha) (sum_ne ne) p a.1
      rwa [rotate_normal ha hb (sum_ne ne),hp] at rel
    have step : distSq (tangent b (child a b c)).1 (rotate a.1 b.1 p) ≤
        (m+1)^2 * ε := by
      rw [tangent_child ha hb ne hc hca,Prod.fst_add,
        rotatePlane_tangent ne (tangent_perp ha hc hca),distSq,add_sub_right_comm]
      apply add_error hm
      · exact (rotate_rel ne (tangent_perp ha hc hca) hp).le.trans h
      · exact (drift_sq ha hb ne).le.trans hd
    have t := ih (m:=m+1) (by linarith) hb (child_unit ha hb ne hc)
      (inversion ha hb ne hc hca).1 rest hs step
    simp only [path,last,parallel,List.length_cons,Nat.cast_add,Nat.cast_one]
    rw [show m+((bs.length:ℚ)+1) = m+1+bs.length by ring]
    exact t

theorem path_error (bs : List Plane) {ε : ℚ}
    (ha : dot a.1 a.1 = 1) (hc : dot c.1 c.1 = 1) (hca : c.1 ≠ a.1)
    (hbs : bends ε bs a) :
    let v := path bs a c
    let w := last bs a
    dot v.1 v.1 = 1 ∧ v.1 ≠ w.1 ∧
      distSq (tangent w v).1 (parallel bs a (tangent a c).1) ≤ (bs.length:ℚ)^2 * ε := by
  simpa using path_induction bs (m:=0) le_rfl ha hc hca hbs (tangent_perp ha hc hca)
    (by simp [distSq,dot])

#print axioms rotatePlane_tangent
#print axioms path_error

end SaddleMount.Strip
