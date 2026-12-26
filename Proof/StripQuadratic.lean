import StripChord

namespace SaddleMount.Strip
open ExplicitNormal EffectivePlane

variable {a b c z : Plane}

theorem scale_move (hz : 0 < gap z) (hc : dot c.1 c.1 = 1) :
    denom z c • move z c = (-gap z) • c + (denom z c + gap z) • z := by
  have h : denom z c + gap z = 2 * eval z (col c) := by
    simp [denom,update,col]
  rw [h]
  have p : denom z c • col (move z c) = update z (col c) := by
    rw [move_col hz hc,smul_inv_smul₀ (denom_pos hz hc).ne']
  have e := congrArg (fun v : Column => (v.1,v.2.1)) p
  exact e

theorem spread (x k : V) :
    dot (x+k) (x+k) = dot k k + 2 * dot x k + dot x x := by
  rw [dot_add,dot_comm x (x+k),dot_add,dot_comm k (x+k),dot_add,dot_comm k x]
  ring

theorem midpoint_delta (ha : dot a.1 a.1 = 1) (hb : dot b.1 b.1 = 1)
    (hne : a.1 ≠ -b.1) (hc : dot c.1 c.1 = 1) :
    let z := through a b (1/2)
    let k := a-z
    denom z c • (-move z c - b) =
      gap z • (c-a) + (gap z - denom z c) • k := by
  intro z k
  have p := scale_move (midpoint ha hb hne).1 hc
  change denom z c • move z c = (-gap z) • c + (denom z c + gap z) • z at p
  have h : b = a - (2:ℚ) • z := by
    unfold z through
    rw [smul_smul,show (2:ℚ)*(1/2) = 1 by norm_num,one_smul]
    abel
  rw [smul_sub,smul_neg,p,h]
  unfold k
  rw [neg_smul,add_smul,sub_smul,smul_sub,smul_sub,smul_sub,smul_sub,two_smul,smul_add]
  abel

theorem error_exact {x k y : V} {g D : ℚ} (hk : k ≠ 0) (hD : D ≠ 0)
    (h : D • y = g • x + (g-D) • k) (hk' : dot k k = g)
    (hp : D = g + 2 * dot x k + dot x x) :
    distSq y (reflect k x) = dot x x ^ 2 / D := by
  have h1 : dot (reflect k x) k = -dot x k := by
    rw [reflect_dot,reflect_self hk]
    simp [dot]
    ring
  have h2 : D • (y-reflect k x) =
      (g-D) • reflect k x - dot x x • k := by
    have hg : g ≠ 0 := hk' ▸ (positive hk).ne'
    rw [smul_sub,h,sub_smul,sub_smul]
    have u : g • reflect k x = g • x - (2 * dot x k) • k := by
      rw [reflect,hk',smul_sub,smul_smul,mul_div_cancel₀ _ hg]
    have v : D • k = g • k + (2 * dot x k) • k + dot x x • k := by
      rw [hp,add_smul,add_smul]
    rw [u,v]
    abel
  have h3 : dot (D • (y-reflect k x)) (D • (y-reflect k x)) = D * dot x x ^ 2 := by
    rw [h2,dot_sub,dot_scale,dot_scale,dot_comm (reflect k x),dot_sub,dot_scale,
      dot_scale,dot_comm k (reflect k x),reflect_inner hk,h1,dot_comm k,dot_sub,
      dot_scale,dot_scale,h1,hk',hp]
    ring
  rw [dot_scale,dot_comm,dot_scale] at h3
  apply (eq_div_iff hD).mpr
  exact mul_left_cancel₀ hD (by rw [distSq,mul_comm _ D]; exact h3)

theorem midpoint_quadratic (ha : dot a.1 a.1 = 1) (hb : dot b.1 b.1 = 1)
    (hne : a.1 ≠ -b.1) (hc : dot c.1 c.1 = 1) :
    let z := through a b (1/2)
    let k := a.1-z.1
    distSq ((-move z c - b).1) (reflect k (c.1-a.1)) =
      distSq c.1 a.1 ^ 2 / denom z c := by
  intro z k
  obtain ⟨hz,e,_⟩ := midpoint ha hb hne
  change 0 < gap z at hz
  change denom z a = gap z at e
  have hk' : dot k k = gap z := (denom_dist ha z).symm.trans e
  have hk : k ≠ 0 := by
    intro h
    rw [← hk',h] at hz
    norm_num [dot] at hz
  refine error_exact hk (denom_pos hz hc).ne'
    (congrArg Prod.fst (midpoint_delta ha hb hne hc)) hk' ?_
  rw [denom_dist hc,distSq,← hk',← spread]
  unfold k
  rw [sub_add_sub_cancel]

#print axioms midpoint_delta
#print axioms midpoint_quadratic

end SaddleMount.Strip
