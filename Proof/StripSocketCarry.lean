import StripSocketActual

noncomputable section
namespace SaddleMount.Strip.Source
open ExplicitNormal EffectivePlane Develop
set_option maxHeartbeats 310000

variable {a b c d : Plane}

theorem volume_gram (a b c : Plane) :
    det a b c ^ 2 =
      dot a.1 a.1 * dot b.1 b.1 * dot c.1 c.1 +
      2 * dot a.1 b.1 * dot b.1 c.1 * dot c.1 a.1 -
      dot a.1 a.1 * dot b.1 c.1 ^ 2 -
      dot b.1 b.1 * dot c.1 a.1 ^ 2 -
      dot c.1 c.1 * dot a.1 b.1 ^ 2 := by
  simp [det,dot,cross]
  ring

theorem carry_det (l : List Hinge) (h : det a b c ≠ 0) :
    det (carryPlanes l a) (carryPlanes l b) (carryPlanes l c) ≠ 0 := by
  have v := pow_ne_zero 2 h
  rw [volume_gram] at v
  intro e
  have w := volume_gram (carryPlanes l a) (carryPlanes l b) (carryPlanes l c)
  simp only [carry_dot,e,zero_pow (by decide : 2 ≠ 0)] at w
  exact v w.symm

theorem carry_offset (l : List Hinge) (a : Plane) (s : ℚ) :
    carryPlanes l (offset a s) = offset (carryPlanes l a) s := by
  induction l generalizing a with
  | nil => rfl
  | cons h l ih =>
    have e : advance h (offset a s) = offset (advance h a) s := by
      refine Prod.ext rfl ?_
      simp only [advance,offset]
      ring
    rw [carryPlanes,e,ih];rfl

theorem carry_point (l : List Hinge) (a : Plane) (x : V) (h : dot x a.1 = a.2) :
    dot (applyPath l x) (carryPlanes l a).1 = (carryPlanes l a).2 := by
  rw [dot_comm,←sub_eq_zero,carry_eval,dot_comm,h,sub_self]

theorem carry_meet (l : List Hinge) (h : det a b c ≠ 0) :
    meet (carryPlanes l a) (carryPlanes l b) (carryPlanes l c) = applyPath l (meet a b c) := by
  obtain ⟨u,w,z⟩ := incidence h
  exact meet_eq (carry_det l h) (carry_point l _ _ u) (carry_point l _ _ w) (carry_point l _ _ z)

theorem carry_rear (l : List Hinge) (h : det a b c ≠ 0) (s : ℚ) :
    rear (carryPlanes l a) (carryPlanes l b) (carryPlanes l c) s =
      applyPath l (rear a b c s) := by
  rw [rear,←carry_offset,←carry_offset]
  exact carry_meet (a:=offset a s) (b:=offset b s) l h

def pull (l : List Hinge) (X : R) : R :=
  (residual (carryPlanes l ((1,0,0),0)) X,residual (carryPlanes l ((0,1,0),0)) X,
   residual (carryPlanes l ((0,0,1),0)) X)

theorem carry_residual (l : List Hinge) (X : R) (a : Plane) :
    residual (carryPlanes l a) X = residual a (pull l X) := by
  have s (a : Plane) (t : ℚ) : residual (t • a) X = t * residual a X := by
    simp [EffectivePlane.residual,inner,lift];ring
  have t (a b : Plane) : residual (a + b) X = residual a X + residual b X := by
    simp [EffectivePlane.residual,inner,lift];ring
  have u (a : Plane) (t : ℚ) : residual (offset a t) X = residual a X - t := by
    simp [EffectivePlane.residual,offset]; ring
  have e : a = offset (a.1.1 • ((1,0,0),0) + a.1.2.1 • ((0,1,0),0) +
      a.1.2.2 • ((0,0,1),0)) a.2 := by
    ext <;> simp [offset]
  conv_lhs => rw [e]
  simp only [carry_offset,carry_add,carry_smul,u,t,s]
  change _ = inner (pull l X) (lift a.1) - _
  unfold inner pull lift
  ring

theorem carry_weld (l : List Hinge) (v : Weld a b c d) :
    Weld (carryPlanes l a) (carryPlanes l b) (carryPlanes l c) (carryPlanes l d) := by
  refine ⟨(carry_dot l _ _).trans v.parent,(carry_dot l _ _).trans v.child,
    (carry_dot l _ _).trans v.incoming,(carry_dot l _ _).trans v.outgoing,
    carry_det l v.first,carry_det l v.second,carry_det l v.third,carry_det l v.fourth,
    ?_,fun s => ?_,fun X => ?_⟩
  · rw [carry_meet l v.second,carry_meet l v.first,v.front]
  · rw [carry_rear l v.second,carry_rear l v.first,v.seam]
  · simp only [carry_residual]
    exact v.interior (pull l X)

#print axioms carry_weld
end SaddleMount.Strip.Source
end
