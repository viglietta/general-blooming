import StripPath

namespace SaddleMount.Strip
open ExplicitNormal EffectivePlane

def value (p : V) (a : Plane) := dot p a.1 - a.2

theorem value_add (p : V) (a c : Plane) : value p (a+c) = value p a + value p c := by
  rw [value,Prod.fst_add,Prod.snd_add,dot_comm,dot_add,dot_comm a.1,dot_comm c.1,
    value,value]
  ring

theorem value_smul (p : V) (a : Plane) (s : ℚ) : value p (s • a) = s * value p a := by
  rw [value,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,dot_comm,dot_scale,dot_comm,value]
  ring

theorem value_sub (p : V) (a c : Plane) : value p (a-c) = value p a - value p c := by
  rw [value,Prod.fst_sub,Prod.snd_sub,dot_comm,dot_sub,dot_comm a.1,dot_comm c.1,
    value,value]
  ring

variable {a b c : Plane} {p q : V}

theorem tangent_trace (hp : dot p a.1 = a.2) :
    value p (tangent a c) = (distSq c.1 a.1)⁻¹ * value p c := by
  have z : value p a = 0 := sub_eq_zero.mpr hp
  rw [tangent,invert,value_add,value_smul,value_smul,value_sub,z]
  ring

theorem front_trace (hp : dot p a.1 = a.2) (hca : c.1 ≠ a.1) :
    dot p (tangent a c).1 = (tangent a c).2 ↔ dot p c.1 = c.2 := by
  have d : 0 < distSq c.1 a.1 := positive (sub_ne_zero.mpr hca)
  rw [← sub_eq_zero,← sub_eq_zero (a:=dot p c.1)]
  change value p (tangent a c) = 0 ↔ value p c = 0
  rw [tangent_trace hp,mul_eq_zero]
  simp [d.ne']

theorem norm_tangent (ha : dot a.1 a.1 = 1) (hc : dot c.1 c.1 = 1) (hca : c.1 ≠ a.1) :
    dot (tangent a c).1 (tangent a c).1 = (distSq c.1 a.1)⁻¹ - 1/4 := by
  let u := (tangent a c).1
  have h : dot u a.1 = 0 := tangent_perp ha hc hca
  have d : 0 < distSq c.1 a.1 := positive (sub_ne_zero.mpr hca)
  have e : u - (1/2:ℚ) • a.1 = (distSq c.1 a.1)⁻¹ • (c.1-a.1) := add_sub_cancel_right _ _
  have a₁ := congrArg (fun x => dot x x) e
  change dot (u - (1/2:ℚ) • a.1) (u - (1/2:ℚ) • a.1) =
    dot ((distSq c.1 a.1)⁻¹ • (c.1-a.1)) ((distSq c.1 a.1)⁻¹ • (c.1-a.1)) at a₁
  rw [dot_sub,dot_comm u (u-_),dot_sub,dot_scale,dot_comm a.1 u,h,dot_scale,
    dot_comm a.1 (u-_),dot_sub,dot_scale,h,ha,dot_scale,
    dot_comm (c.1-a.1),dot_scale,← distSq,inv_mul_cancel₀ d.ne'] at a₁
  change dot u u = _
  linarith only [a₁]

theorem rear_shift (ha : dot a.1 a.1 = 1) (hc : dot c.1 c.1 = 1)
    (hca : c.1 ≠ a.1) {τ : ℚ}
    (hp : dot p a.1 = a.2) (hp' : dot p c.1 = c.2)
    (hq : dot q a.1 = a.2-τ) (hq' : dot q c.1 = c.2) :
    let u := (tangent a c).1
    dot (q-p) u = τ * (dot u u - 1/4) := by
  have x : value q a = -τ := by rw [value,hq]; ring
  have y : value q c = 0 := sub_eq_zero.mpr hq'
  have z : value p c = 0 := sub_eq_zero.mpr hp'
  have r : dot (q-p) (tangent a c).1 = value q (tangent a c) - value p (tangent a c) := by
    rw [dot_sub,value,value]
    ring
  intro u
  unfold u
  rw [r,tangent_trace hp,z,norm_tangent ha hc hca,tangent,invert,
    value_add,value_smul,value_sub,value_smul,x,y]
  ring

theorem hinge_trace (hp : dot p a.1 = a.2) (hq : dot p b.1 = b.2) :
    value p (affine a b c) = value p c ∧ value p (drift a b) = 0 := by
  have x : value p a = 0 := sub_eq_zero.mpr hp
  have y : value p b = 0 := sub_eq_zero.mpr hq
  simp only [affine,drift,pole,through,value_sub,value_smul,x,y,sub_zero,mul_zero,and_self]

#print axioms front_trace
#print axioms norm_tangent
#print axioms rear_shift
#print axioms hinge_trace

end SaddleMount.Strip
