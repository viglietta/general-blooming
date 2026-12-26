import DividerSolve

namespace SaddleMount.ExplicitNormal

abbrev V := ℚ × ℚ × ℚ

def dot (x y : V) : ℚ := x.1*y.1 + x.2.1*y.2.1 + x.2.2*y.2.2

def distSq (x y : V) : ℚ := dot (x-y) (x-y)

def vol (x y z : V) : ℚ :=
  x.1 * (y.2.1*z.2.2 - y.2.2*z.2.1) +
  x.2.1 * (y.2.2*z.1 - y.1*z.2.2) +
  x.2.2 * (y.1*z.2.1 - y.2.1*z.1)

theorem dot_comm (x y : V) : dot x y = dot y x := by unfold dot; ring
theorem dot_add (x y z : V) : dot (x+y) z = dot x z + dot y z := by
  simp [dot]; ring
theorem dot_sub (x y z : V) : dot (x-y) z = dot x z - dot y z := by
  simp [dot]; ring
theorem dot_scale (c : ℚ) (x y : V) : dot (c • x) y = c * dot x y := by
  simp [dot]; ring

theorem positive {x : V} (hx : x ≠ 0) : 0 < dot x x := by
  by_contra! h
  unfold dot at h
  have h₀ := mul_self_nonneg x.1
  have h₁ := mul_self_nonneg x.2.1
  have h₂ := mul_self_nonneg x.2.2
  apply hx
  ext <;> simp only [Prod.fst_zero, Prod.snd_zero] <;> nlinarith

theorem unit_ne {x : V} (h : dot x x = 1) : x ≠ 0 := by
  rintro rfl
  norm_num [dot] at h

def reflect (k x : V) : V := x - (2 * dot x k / dot k k) • k

theorem reflect_fixed {k x : V} (h : dot x k = 0) : reflect k x = x := by
  simp [reflect,h]

theorem reflect_self {k : V} (hk : k ≠ 0) : reflect k k = -k := by
  have e : 2 * dot k k / dot k k = 2 :=
    mul_div_cancel_right₀ _ (positive hk).ne'
  rw [reflect,e,two_smul]; abel

theorem reflect_sub (k x y : V) :
    reflect k (x-y) = reflect k x - reflect k y := by
  simp only [reflect,dot_sub,mul_sub,sub_div,sub_smul]
  abel

theorem reflect_smul (k x : V) (t : ℚ) :
    reflect k (t • x) = t • reflect k x := by
  rw [reflect,dot_scale,reflect,smul_sub,smul_smul]
  congr 2
  ring

theorem reflect_dot (k x y : V) : dot (reflect k x) y = dot x (reflect k y) := by
  rw [reflect,dot_sub,dot_scale,dot_comm k y,dot_comm x (reflect k y),
    reflect,dot_sub,dot_scale,dot_comm k x,dot_comm y x]
  ring

theorem reflect_twice {k : V} (hk : k ≠ 0) (x : V) : reflect k (reflect k x) = x := by
  have neg : dot (reflect k x) k = -dot x k := by
    rw [reflect_dot,reflect_self hk]
    simp [dot]; ring
  rw [reflect,neg,mul_neg,neg_div,neg_smul,reflect]
  abel

theorem reflect_inner {k : V} (hk : k ≠ 0) (x y : V) :
    dot (reflect k x) (reflect k y) = dot x y := by
  rw [reflect_dot,reflect_twice hk]

theorem reflect_dist {k : V} (hk : k ≠ 0) (x y : V) :
    distSq (reflect k x) (reflect k y) = distSq x y := by
  rw [distSq,← reflect_sub,reflect_inner hk,distSq]

theorem reflect_unit {k n : V} (hk : k ≠ 0) (hn : dot n n = 1) :
    dot (reflect k n) (reflect k n) = 1 :=
  (reflect_inner hk n n).trans hn

theorem reflect_perp {v k n : V} (hv : dot v k = 0) (hn : dot v n = 0) :
    dot v (reflect k n) = 0 := by
  rw [← reflect_dot,reflect_fixed hv,hn]

private theorem expand_vol (x y z k : V) (r s t : ℚ) :
    vol (x - r • k) (y - s • k) (z - t • k) =
      vol x y z - r * vol k y z - s * vol x k z - t * vol x y k := by
  simp [vol]; ring

private theorem cofactor (x y z k : V) :
    dot k k * vol x y z =
      dot x k * vol k y z + dot y k * vol x k z + dot z k * vol x y k := by
  unfold dot vol
  ring

theorem reflect_vol {k : V} (hk : k ≠ 0) (x y z : V) :
    vol (reflect k x) (reflect k y) (reflect k z) = -vol x y z := by
  unfold reflect
  rw [expand_vol]
  have hp := (positive hk).ne'
  field_simp
  linear_combination 2 * cofactor x y z k

def rotate (a b x : V) := reflect (a+b) (reflect a x)

variable {a b v : V}

theorem rotate_normal (ha : dot a a = 1) (hb : dot b b = 1) (hp : a+b ≠ 0) :
    rotate a b a = b := by
  have ratio : 2 * dot (-a) (a+b) / dot (a+b) (a+b) = -1 := by
    apply (div_eq_iff (positive hp).ne').mpr
    unfold dot at *
    simp
    linear_combination hb - ha
  rw [rotate,reflect_self (unit_ne ha),reflect,ratio,neg_smul,one_smul]
  abel

theorem rotate_fixed (ha : dot v a = 0) (hb : dot v b = 0) :
    rotate a b v = v := by
  rw [rotate,reflect_fixed ha]
  apply reflect_fixed
  rw [dot_comm,dot_add,dot_comm a v,dot_comm b v,ha,hb,add_zero]

theorem rotate_inner (ha : a ≠ 0) (hp : a+b ≠ 0) (x y : V) :
    dot (rotate a b x) (rotate a b y) = dot x y := by
  rw [rotate,rotate,reflect_inner hp,reflect_inner ha]

theorem rotate_vol (ha : a ≠ 0) (hp : a+b ≠ 0) (x y z : V) :
    vol (rotate a b x) (rotate a b y) (rotate a b z) = vol x y z := by
  unfold rotate
  rw [reflect_vol hp,reflect_vol ha,neg_neg]

def turn (o a b x : V) := o + rotate a b (x-o)

theorem turn_sub (o a b x y : V) :
    turn o a b x - turn o a b y = rotate a b (x-y) := by
  unfold turn rotate
  rw [add_sub_add_left_eq_sub,← reflect_sub,← reflect_sub,sub_sub_sub_cancel_right]

theorem turn_line (o a b x v : V) (t : ℚ) :
    turn o a b (x + t • v) = turn o a b x + t • rotate a b v := by
  apply sub_eq_iff_eq_add'.mp
  rw [turn_sub,add_sub_cancel_left,rotate,reflect_smul,reflect_smul]
  rfl

theorem turn_hinge (ha : dot v a = 0) (hb : dot v b = 0) (o : V) (t : ℚ) :
    turn o a b (o + t • v) = o + t • v := by
  rw [turn,add_sub_cancel_left,rotate_fixed]
  · rw [dot_scale,ha,mul_zero]
  · rw [dot_scale,hb,mul_zero]

theorem turn_plane (ha : dot a a = 1) (hb : dot b b = 1) (hp : a+b ≠ 0)
    (o x : V) : dot (turn o a b x - o) b = dot (x-o) a := by
  have h := rotate_inner (unit_ne ha) hp (x-o) a
  rw [rotate_normal ha hb hp] at h
  rwa [turn,add_sub_cancel_left]

theorem turn_dist (ha : a ≠ 0) (hp : a+b ≠ 0) (o x y : V) :
    distSq (turn o a b x) (turn o a b y) = distSq x y := by
  rw [distSq,turn_sub,rotate_inner ha hp,distSq]

theorem turn_vol (ha : a ≠ 0) (hp : a+b ≠ 0) (o p x y z : V) :
    vol (turn o a b x - turn o a b p) (turn o a b y - turn o a b p)
      (turn o a b z - turn o a b p) = vol (x-p) (y-p) (z-p) := by
  rw [turn_sub,turn_sub,turn_sub,rotate_vol ha hp]

#print axioms reflect_perp
#print axioms reflect_unit
#print axioms rotate_normal
#print axioms turn_hinge
#print axioms turn_line
#print axioms turn_plane
#print axioms turn_dist
#print axioms turn_vol

end SaddleMount.ExplicitNormal
