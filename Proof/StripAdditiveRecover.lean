import StripAdditive

namespace SaddleMount.Strip.Source
open ExplicitNormal EffectivePlane Develop

def recover (a t : Plane) : Plane :=
  let v := t - (1/2:ℚ) • a
  a + (dot v.1 v.1)⁻¹ • v

def normFactor (P : ℚ) (n : Plane) := P^2*dot n.1 n.1
def axial (P : ℚ) (n : Plane) := (normFactor P n-1)/(normFactor P n+1)
def lateral (P : ℚ) (n : Plane) := (2*P)/(normFactor P n+1)
def makeSide (P : ℚ) (a n : Plane) := axial P n • a + lateral P n • n
def effective (P : ℚ) (n d : Plane) := n + (2/P) • d

variable {a n c : Plane} {P : ℚ}

theorem recover_tangent (h : c.1 ≠ a.1) : recover a (tangent a c) = c := by
  have e : 0 < distSq c.1 a.1 := positive (sub_ne_zero.mpr h)
  have w : dot (invert a c).1 (invert a c).1 = (distSq c.1 a.1)⁻¹ := by
    rw [invert,Prod.smul_fst,dot_scale,dot_comm,dot_scale,Prod.fst_sub,←distSq,
      inv_mul_cancel₀ e.ne',mul_one]
  simp only [recover,tangent,add_sub_cancel_right,w,inv_inv]
  rw [invert]
  rw [smul_inv_smul₀ e.ne',add_sub_cancel]

theorem carry_recover (l : List Hinge) (a t : Plane) :
    carryPlanes l (recover a t) = recover (carryPlanes l a) (carryPlanes l t) := by
  simp only [recover,carry_add,carry_smul,carry_sub]
  rw [←carry_smul,←carry_sub,carry_dot]

theorem factor_pos (P : ℚ) (n : Plane) : 0 < normFactor P n+1 :=
  add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) (nn _)) one_pos

theorem recover_side (ha : dot a.1 a.1 = 1) (hp : dot n.1 a.1 = 0) (P : ℚ) :
    recover a ((P/2) • n) = makeSide P a n := by
  let v := (P/2) • n - (1/2:ℚ) • a
  have e : dot v.1 v.1 = (normFactor P n + 1)/4 := by
    simp only [v,Prod.fst_sub,Prod.smul_fst,dot_sub,dot_scale]
    rw [dot_comm n.1,dot_sub,dot_scale,dot_scale,dot_comm a.1 n.1,hp,
      dot_comm a.1 (_-_),dot_sub,dot_scale,dot_scale,hp,ha]
    unfold normFactor
    ring
  have pos := factor_pos P n
  change a + (dot v.1 v.1)⁻¹ • v = _
  rw [e,makeSide,show v = _ from (rfl : v = (P/2) • n - (1/2:ℚ) • a),smul_sub,smul_smul,smul_smul,
    add_sub_left_comm,←one_smul ℚ a,smul_smul,mul_one,←sub_smul]
  unfold axial lateral
  rw [add_comm,one_smul]
  congr 2 <;> field_simp <;> ring

theorem effective_shift (hP : P ≠ 0) (n d : Plane) :
    (P/2) • effective P n d = (P/2) • n + d := by
  rw [effective,smul_add,smul_smul,show P/2*(2/P) = 1 by field_simp,one_smul]

theorem effective_perp {d : Plane} (hp : dot n.1 a.1 = 0) (hd : dot d.1 a.1 = 0)
    (P : ℚ) : dot (effective P n d).1 a.1 = 0 := by
  rw [effective,Prod.fst_add,Prod.smul_fst,dot_add,dot_scale,hp,hd];ring

theorem transmitted_side {m : ℕ} {p : Fin m → Plane} {u : Fin m → ℚ}
    (ha : dot a.1 a.1 = 1) (unit : ∀ j, dot (p j).1 (p j).1 = 1)
    (perp : ∀ j, dot (p j).1 a.1 = 0) (hr : ∀ j, 1 ≤ (u j)^2)
    (hn : dot n.1 n.1 = 1) (hp : dot n.1 a.1 = 0) (hP : P ≠ 0) {i : ℕ} (hi : i ≤ m) :
    let bs := supports a p u i
    let l := hinges a p u i hi
    path bs a (fresh P a n) =
      carryPlanes l (makeSide P a (effective P n (driftSum p u i))) := by
  intro bs l
  have s := (supports_spec ha unit perp hr hi).2.1
  have t := path_error bs ha (fresh_unit P ha hn hp) (fresh_ne P ha hn hp) s
  have ne := effective_perp hp (drift_perp perp u i) P
  rw [←recover_side ha ne P,effective_shift hP,carry_recover,(carry_supports ha unit perp hr hi).1,
    ←correction ha unit perp hr hn hp P hi]
  exact (recover_tangent t.2.1).symm

#print axioms transmitted_side
end SaddleMount.Strip.Source
