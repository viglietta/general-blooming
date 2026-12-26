import StripRadius
import ShellCreaseFit

namespace SaddleMount.Strip
open ExplicitNormal EffectivePlane

def vertical : V := (0,0,1)
def chart (a : Plane) (x : V) := reflect (a.1 - vertical) x
def U (a : Plane) := chart a (1,0,0)
def W (a : Plane) := chart a (0,1,0)

theorem chart_inner (a : Plane) (v w : V) :
    dot (chart a v) (chart a w) = dot v w := by
  unfold chart
  by_cases h : a.1 = vertical
  · rw [h,sub_self]
    simp [reflect]
  exact reflect_inner (sub_ne_zero.mpr h) v w

variable {a : Plane}

theorem chart_vertical (ha : dot a.1 a.1 = 1) : chart a vertical = a.1 := by
  by_cases h : a.1 = vertical
  · simp [chart,h,reflect]
  have e : 2 * dot vertical (a.1-vertical) / dot (a.1-vertical) (a.1-vertical) = -1 := by
    apply (div_eq_iff (positive (sub_ne_zero.mpr h)).ne').mpr
    rw [dot_comm vertical,dot_sub,dot_sub,dot_comm a.1 (a.1-_),dot_sub,
      dot_comm vertical (a.1-_),dot_sub,ha,dot_comm vertical a.1,
      show dot vertical vertical = 1 by norm_num [vertical,dot]]
    ring
  rw [chart,reflect,e,neg_smul,one_smul]
  abel

theorem chart_x (a : Plane) (v : V) : dot (U a) v = (chart a v).1 := by
  rw [U,chart,reflect_dot]
  simp [dot,chart]

theorem chart_y (a : Plane) (v : V) : dot (W a) v = (chart a v).2.1 := by
  rw [W,chart,reflect_dot]
  simp [dot,chart]

theorem chart_z (ha : dot a.1 a.1 = 1) (v : V) : dot a.1 v = (chart a v).2.2 := by
  have h := reflect_dot (a.1-vertical) vertical v
  change dot (chart a vertical) v = dot vertical (chart a v) at h
  rw [chart_vertical ha] at h
  simpa [vertical,dot] using h

theorem axis (ha : dot a.1 a.1 = 1) :
    dot (U a) (U a) = 1 ∧ dot (W a) (W a) = 1 ∧ dot (U a) (W a) = 0 ∧
    dot (U a) a.1 = 0 ∧ dot (W a) a.1 = 0 := by
  have e (v : V) : dot (chart a v) a.1 = dot v vertical :=
    (congrArg (dot (chart a v)) (chart_vertical ha).symm).trans (chart_inner a v vertical)
  simp only [U,W,e,chart_inner]
  norm_num [dot,vertical]

theorem chart_unit (ha : dot a.1 a.1 = 1) {v : V} (hv : dot v a.1 = 0) :
    (dot (U a) v)^2 + (dot (W a) v)^2 = dot v v := by
  have e := (chart_z ha v).symm.trans ((dot_comm a.1 v).trans hv)
  rw [chart_x,chart_y,← chart_inner a v v]
  simp [dot,e,sq]

noncomputable section

def world (a : Plane) (P : R) : R :=
  P.1 • lift (U a) + P.2.1 • lift (W a) + ((a.2:ℝ)-P.2.2) • lift a.1

theorem world_inner (a : Plane) (P : R) (n : V) :
    inner (world a P) (lift n) = P.1 * dot (U a) n + P.2.1 * dot (W a) n +
      ((a.2:ℝ)-P.2.2) * dot a.1 n := by
  rw [← lift_dot,← lift_dot,← lift_dot]
  simp [world,inner]
  ring

theorem world_front (ha : dot a.1 a.1 = 1) (P : R) : residual a (world a P) = -P.2.2 := by
  obtain ⟨_,_,_,u,w⟩ := axis ha
  rw [EffectivePlane.residual,world_inner,ha,u,w]
  simp

theorem world_rigid (ha : dot a.1 a.1 = 1) (P Q : R) :
    SaddleShell.sqDist (world a P) (world a Q) = SaddleShell.sqDist P Q := by
  have eq (v : V) : inner (world a P - world a Q) (lift v) =
      inner (world a P) (lift v) - inner (world a Q) (lift v) := by simp [inner]; ring
  obtain ⟨u,w,z,j,k⟩ := axis ha
  have t : SaddleShell.sqDist (world a P) (world a Q) =
      (P.1-Q.1) * inner (world a P - world a Q) (lift (U a)) +
      (P.2.1-Q.2.1) * inner (world a P - world a Q) (lift (W a)) +
      (Q.2.2-P.2.2) * inner (world a P - world a Q) (lift a.1) := by
    simp [SaddleShell.sqDist,inner,world]
    ring
  rw [t,eq,eq,eq]
  simp only [world_inner,dot_comm (W a) (U a),dot_comm a.1 (U a),dot_comm a.1 (W a),
    u,w,z,j,k,ha,Rat.cast_zero,Rat.cast_one,SaddleShell.sqDist]
  ring

def placement (ha : dot a.1 a.1 = 1) : SaddleShell.Placement :=
  SaddleShell.Placement.ofRigid (world a) (by unfold world; fun_prop) (world_rigid ha)

variable {c : Plane}

def side (τ : ℝ) (ha : dot a.1 a.1 = 1) (hc : dot c.1 c.1 = 1)
    (neq : c.1 ≠ a.1) (pos : 0 < radius a c) : SaddleShell.Side where
  a := (dot (U a) (tangent a c).1:ℝ) / radius a c
  b := (dot (W a) (tangent a c).1:ℝ) / radius a c
  h := ((tangent a c).2:ℝ) / radius a c
  shift := shift a c τ
  unit := by
    rw [div_pow,div_pow,← add_div,div_eq_iff (pow_pos pos 2).ne',one_mul,radius_sq]
    exact_mod_cast chart_unit ha (tangent_perp ha hc neq)

theorem tangent_residual (a c : Plane) (x : R) :
    EffectivePlane.residual (tangent a c) x =
      ((distSq c.1 a.1:ℝ))⁻¹ * (EffectivePlane.residual c x - EffectivePlane.residual a x)
        + (1/2)*EffectivePlane.residual a x := by
  simp [EffectivePlane.residual,tangent,invert,inner,lift]
  ring

theorem side_formula (τ : ℝ) (P : R) (ha : dot a.1 a.1 = 1) (hc : dot c.1 c.1 = 1)
    (neq : c.1 ≠ a.1) (pos : 0 < radius a c) :
    let L := side τ ha hc neq pos
    radius a c * L.slack P.1 P.2.1 P.2.2 =
      -(distSq c.1 a.1:ℝ)⁻¹ * EffectivePlane.residual c (world a (SaddleShell.placed τ P)) := by
  have h := tangent_residual a c (world a (SaddleShell.placed τ P))
  have e : (dot a.1 (tangent a c).1:ℝ) = 0 := by
    rw [dot_comm,tangent_perp ha hc neq,Rat.cast_zero]
  rw [world_front ha,EffectivePlane.residual,world_inner,e] at h
  have t : radius a c ^ 2 = (distSq c.1 a.1:ℝ)⁻¹ - 1/4 := by
    rw [radius_sq,norm_tangent ha hc neq]
    push_cast
    rfl
  simp only [SaddleShell.placed] at h
  dsimp only [side,SaddleShell.Side.slack,shift,advance,SaddleShell.placed]
  rw [t]
  rw [mul_sub,mul_sub,mul_add,mul_div_cancel₀ _ pos.ne',mul_left_comm (radius a c),
    mul_div_cancel₀ _ pos.ne',← mul_assoc (radius a c),mul_div_cancel₀ _ pos.ne',← mul_assoc (radius a c),
    mul_div_cancel₀ _ pos.ne']
  linarith only [h]

theorem side_inside (τ : ℝ) (P : R) (ha : dot a.1 a.1 = 1) (hc : dot c.1 c.1 = 1)
    (neq : c.1 ≠ a.1) (pos : 0 < radius a c) :
    0 ≤ (side τ ha hc neq pos).slack P.1 P.2.1 P.2.2 ↔
    EffectivePlane.residual c (world a (SaddleShell.placed τ P)) ≤ 0 := by
  have e : (0:ℝ) < distSq c.1 a.1 := by
    exact_mod_cast (show (0:ℚ) < distSq c.1 a.1 from positive (sub_ne_zero.mpr neq))
  rw [← mul_nonneg_iff_of_pos_left pos,side_formula,neg_mul,neg_nonneg,
    ← mul_zero (distSq c.1 a.1:ℝ)⁻¹,mul_le_mul_iff_of_pos_left (inv_pos.mpr e),mul_zero]

theorem side_boundary (τ : ℝ) (P : R) (ha : dot a.1 a.1 = 1) (hc : dot c.1 c.1 = 1)
    (neq : c.1 ≠ a.1) (pos : 0 < radius a c) :
    (side τ ha hc neq pos).slack P.1 P.2.1 P.2.2 = 0 ↔
    EffectivePlane.residual c (world a (SaddleShell.placed τ P)) = 0 := by
  have e : (0:ℝ) < distSq c.1 a.1 := by
    exact_mod_cast (show (0:ℚ) < distSq c.1 a.1 from positive (sub_ne_zero.mpr neq))
  rw [← mul_right_inj' pos.ne',mul_zero,side_formula,mul_eq_zero]
  simp [e.ne']

theorem side_strict (τ : ℝ) (P : R) (ha : dot a.1 a.1 = 1) (hc : dot c.1 c.1 = 1)
    (neq : c.1 ≠ a.1) (pos : 0 < radius a c) :
    0 < (side τ ha hc neq pos).slack P.1 P.2.1 P.2.2 ↔
    EffectivePlane.residual c (world a (SaddleShell.placed τ P)) < 0 := by
  rw [lt_iff_le_and_ne,lt_iff_le_and_ne,ne_comm,side_inside,ne_eq,side_boundary]

variable {n : Plane} {r : ℚ}

def firstSide (hr : 2 ≤ r) (ha : dot a.1 a.1 = 1) (hn : dot n.1 n.1 = 1)
    (hp : dot n.1 a.1 = 0) :=
  side ((span r:ℝ)^2) ha (fresh_unit r ha hn hp) (fresh_ne r ha hn hp)
    (by rw [fresh_radius hr ha hn hp]; have : (2:ℝ) ≤ r := by exact_mod_cast hr
        linarith)

theorem firstSide_data (hr : 2 ≤ r) (ha : dot a.1 a.1 = 1) (hn : dot n.1 n.1 = 1)
    (hp : dot n.1 a.1 = 0) :
    let L := firstSide hr ha hn hp
    L.a = dot (U a) n.1 ∧ L.b = dot (W a) n.1 ∧ L.h = n.2 ∧ L.shift = span r := by
  have u : (2:ℝ) ≤ r := by exact_mod_cast hr
  have h : (r:ℝ)/2 ≠ 0 := by linarith
  refine ⟨?_,?_,?_,fresh_width hr ha hn hp⟩ <;>
    simp only [firstSide,side,fresh_tangent r ha hn hp,fresh_radius hr ha hn hp,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  · rw [dot_comm,dot_scale,dot_comm]
    push_cast
    exact mul_div_cancel_left₀ _ h
  · rw [dot_comm,dot_scale,dot_comm]
    push_cast
    exact mul_div_cancel_left₀ _ h
  · push_cast
    exact mul_div_cancel_left₀ _ h

#print axioms placement
#print axioms side_formula
#print axioms side_inside
#print axioms side_strict
#print axioms firstSide_data

end
end SaddleMount.Strip
