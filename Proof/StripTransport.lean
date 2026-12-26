import EffectivePlaneShell

namespace SaddleMount.Strip
open ExplicitNormal EffectivePlane

abbrev Column := V × ℚ × ℚ

def col (p : Plane) : Column := (p.1,p.2,1)

def plane (v : Column) : Plane := (v.2.2⁻¹ • v.1, v.2.2⁻¹ * v.2.1)

def through (a b : Plane) (t : ℚ) : Plane := t • (a - b)

def gap (z : Plane) : ℚ := 1 - dot z.1 z.1

def eval (z : Plane) (v : Column) : ℚ := v.2.2 - dot v.1 z.1

def update (z : Plane) (v : Column) : Column :=
  (-gap z) • v + (2 * eval z v) • col z

def denom (z c : Plane) : ℚ := (update z (col c)).2.2

def move (z c : Plane) : Plane := plane (update z (col c))

def pair (u v : Column) := dot u.1 v.1 - u.2.2 * v.2.2

theorem pair_left_add (u v w : Column) : pair (u+v) w = pair u w + pair v w := by
  simp only [pair, Prod.fst_add, Prod.snd_add, dot_add]
  ring

theorem pair_left_smul (q : ℚ) (u v : Column) : pair (q • u) v = q * pair u v := by
  simp only [pair, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, dot_scale]
  ring

theorem pair_symm (u v : Column) : pair u v = pair v u := by
  rw [pair,pair,dot_comm,mul_comm]

theorem pair_col (z : Plane) (v : Column) : pair v (col z) = -eval z v := by
  simp [pair,col,eval,neg_sub]

theorem eval_add (z : Plane) (v w : Column) : eval z (v+w) = eval z v + eval z w := by
  simp only [eval, Prod.fst_add, Prod.snd_add, dot_add]
  ring

theorem eval_smul (z : Plane) (q : ℚ) (v : Column) : eval z (q • v) = q * eval z v := by
  simp only [eval, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, dot_scale]
  ring

theorem eval_self (z : Plane) : eval z (col z) = gap z := rfl

theorem eval_update (z : Plane) (v : Column) : eval z (update z v) = gap z * eval z v := by
  rw [update,eval_add,eval_smul,eval_smul,eval_self]
  ring

theorem update_add (z : Plane) (u v : Column) :
    update z (u+v) = update z u + update z v := by
  rw [update,eval_add,smul_add,mul_add,add_smul,update,update]
  abel

theorem update_smul (z : Plane) (q : ℚ) (v : Column) :
    update z (q • v) = q • update z v := by
  rw [update,eval_smul,update,smul_add,smul_smul,smul_smul,smul_smul,
    mul_comm _ q,mul_left_comm (2:ℚ) q]

theorem update_twice (z : Plane) (v : Column) :
    update z (update z v) = gap z ^ 2 • v := by
  rw [update,eval_update,update,smul_add,smul_smul,smul_smul,
    neg_mul_neg,← sq,show -gap z * (2 * eval z v) = -(2 * (gap z * eval z v)) by ring,
    neg_smul]
  abel

theorem pair_update (z : Plane) (u v : Column) :
    pair (update z u) (update z v) = gap z ^ 2 * pair u v := by
  rw [update,pair_left_add,pair_left_smul,pair_left_smul,
    pair_symm (col z),pair_col,eval_update,pair_symm u,update,pair_left_add,
    pair_left_smul,pair_left_smul,pair_symm (col z),pair_col,pair_symm v u]
  ring

theorem quadratic (z : Plane) (v : Column) :
    pair (update z v) (update z v) = gap z ^ 2 * pair v v :=
  pair_update z v v

theorem denom_eq (z c : Plane) :
    denom z c = 1 + dot z.1 z.1 - 2 * dot c.1 z.1 := by
  simp [denom,update,col,eval,gap]
  ring

theorem denom_dist {c : Plane} (hc : dot c.1 c.1 = 1) (z : Plane) :
    denom z c = distSq c.1 z.1 := by
  rw [denom_eq,distSq,dot_sub,dot_comm c.1 (c.1-z.1),dot_sub,
    dot_comm z.1 (c.1-z.1),dot_sub,hc,dot_comm z.1 c.1]
  ring

theorem denom_pos {z c : Plane} (hz : 0 < gap z) (hc : dot c.1 c.1 = 1) :
    0 < denom z c := by
  rw [denom_dist hc,distSq]
  refine positive (sub_ne_zero.mpr ?_)
  intro h
  rw [gap,← h,hc,sub_self] at hz
  exact lt_irrefl _ hz

theorem project {v : Column} (hv : v.2.2 ≠ 0) :
    col (plane v) = v.2.2⁻¹ • v := by
  simp only [col,plane]
  exact Prod.ext rfl (Prod.ext rfl (inv_mul_cancel₀ hv).symm)

theorem unit_pair {p : Plane} : pair (col p) (col p) = 0 ↔ dot p.1 p.1 = 1 := by
  simp [pair,col,sub_eq_zero]

theorem move_col {z c : Plane} (hz : 0 < gap z) (hc : dot c.1 c.1 = 1) :
    col (move z c) = (denom z c)⁻¹ • update z (col c) :=
  project (denom_pos hz hc).ne'

theorem move_unit {z c : Plane} (hz : 0 < gap z) (hc : dot c.1 c.1 = 1) :
    dot (move z c).1 (move z c).1 = 1 := by
  rw [← unit_pair,move_col hz hc,pair_left_smul,pair_symm,pair_left_smul,
      quadratic,unit_pair.mpr hc,mul_zero,mul_zero,mul_zero]

theorem move_twice {z c : Plane} (hz : 0 < gap z) (hc : dot c.1 c.1 = 1) :
    move z (move z c) = c := by
  have d := (denom_pos hz hc).ne'
  have g := hz.ne'
  rw [move,move_col hz hc,update_smul,update_twice,smul_smul]
  have h := mul_ne_zero (inv_ne_zero d) (pow_ne_zero 2 g)
  simp only [plane,col,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_one,
      smul_smul,← mul_assoc,inv_mul_cancel₀ h,one_smul,one_mul]

theorem pair_dist {p q : Plane} (hp : dot p.1 p.1 = 1) (hq : dot q.1 q.1 = 1) :
    distSq p.1 q.1 = -2 * pair (col p) (col q) := by
  rw [distSq,dot_sub,dot_comm p.1 (p.1-q.1),dot_sub,dot_comm q.1 (p.1-q.1),
    dot_sub,hp,hq,dot_comm q.1 p.1]
  simp only [pair,col]
  ring

theorem sensitivity {z p q : Plane} (hz : 0 < gap z)
    (hp : dot p.1 p.1 = 1) (hq : dot q.1 q.1 = 1) :
    distSq (move z p).1 (move z q).1 =
      gap z ^ 2 * distSq p.1 q.1 / (denom z p * denom z q) := by
  rw [pair_dist (move_unit hz hp) (move_unit hz hq),pair_dist hp hq,
    move_col hz hp,move_col hz hq,pair_left_smul,pair_symm,pair_left_smul,
    pair_update,pair_symm (col q),div_eq_mul_inv,mul_inv]
  ring

#print axioms update_twice
#print axioms pair_update
#print axioms move_unit
#print axioms move_twice
#print axioms sensitivity

end SaddleMount.Strip
