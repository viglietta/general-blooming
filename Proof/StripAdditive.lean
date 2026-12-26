import StripSocketProgram

namespace SaddleMount.Strip.Source
open ExplicitNormal EffectivePlane

set_option maxHeartbeats 350000
variable {a b c n : Plane} {r : ℚ}

theorem bend_drift (ha : dot a.1 a.1 = 1) (hn : dot n.1 n.1 = 1)
    (hp : dot n.1 a.1 = 0) (hr : 1 ≤ r^2) :
    let b := fresh r a n
    drift a b = r⁻¹ • rotatePlane a b n := by
  intro b
  let K := pole a b
  have ur : r ≠ 0 := by intro e;rw [e] at hr;norm_num at hr
  have p : 0 < r^2+1 := by positivity
  obtain ⟨v,_,_,_,za,zn⟩ := turn ha hn hp hr
  change dot b.1 a.1 = _ at za
  change dot b.1 n.1 = _ at zn
  have x : dot n.1 K.1 = r/(r^2+1) := by
    rw [dot_comm,show K = _ from pole_eq a b,Prod.smul_fst,Prod.fst_add,dot_scale,
      dot_add,zn,dot_comm a.1,hp]
    field_simp;ring
  have y : dot K.1 K.1 = r^2/(r^2+1) := by
    have e : dot a.1 K.1 = dot K.1 K.1 :=
      (pole_facts ha v).2.1.trans (pole_facts ha v).1.symm
    rw [←e,dot_comm,show K = _ from pole_eq a b,Prod.smul_fst,Prod.fst_add,dot_scale,
      dot_add,za,ha]
    field_simp;ring
  change b - (dot K.1 K.1)⁻¹ • K = r⁻¹ • (n - (2*dot n.1 K.1 / dot K.1 K.1) • K)
  rw [x,y,show K = _ from pole_eq a b]
  unfold b
  ext <;> simp [fresh] <;> field_simp <;> ring

theorem rotate_comb (a b c n : Plane) (s : ℚ) :
    rotatePlane a b (c + s • n) =
      rotatePlane a b c + s • rotatePlane a b n := by
  simp only [rotatePlane,Prod.fst_add,Prod.smul_fst,dot_add,dot_scale]
  rw [show ∀ u v d : ℚ, 2*(u+s*v)/d = 2*u/d+s*(2*v/d) by intros;ring,
    add_smul,mul_smul,smul_sub]
  abel

theorem push_comb (bs : List Plane) (a c n : Plane) (s : ℚ) :
    push bs a (c + s • n) = push bs a c + s • push bs a n := by
  induction bs generalizing a c n with
  | nil => rfl
  | cons b bs ih => rw [push,rotate_comb,ih];rfl

theorem path_snoc (bs : List Plane) (a b c : Plane) :
    path (bs++[b]) a c = child (last bs a) b (path bs a c) := by
  induction bs generalizing a c with
  | nil => rfl
  | cons u us ih => rw [List.cons_append,path,ih];rfl

theorem step_in_root (bs : List Plane) (ha : dot a.1 a.1 = 1) (h : bends 4 bs a)
    (hc : dot c.1 c.1 = 1) (hca : c.1 ≠ a.1)
    (hn : dot n.1 n.1 = 1) (hp : dot n.1 a.1 = 0) (hr : 1 ≤ r^2)
    (t : Plane) (u : tangent (last bs a) (path bs a c) = push bs a t) :
    let ps := bs++[next bs a n r]
    tangent (last ps a) (path ps a c) = push ps a (t + r⁻¹ • n) := by
  obtain ⟨e,f,g⟩ := push_props bs ha h hn hp
  obtain ⟨v,y,_,_,_⟩ := turn e f g hr
  obtain ⟨o,z,_⟩ := path_error bs ha hc hca h
  simp only [last_snoc,path_snoc,push_snoc]
  rw [next,tangent_child e v y o z,u,push_comb,rotate_comb,bend_drift e f g hr]

variable {m : ℕ}

def driftSum (p : Fin m → Plane) (u : Fin m → ℚ) : ℕ → Plane
  | 0 => 0
  | i+1 => if h : i < m then driftSum p u i + (u ⟨i,h⟩)⁻¹ • p ⟨i,h⟩ else driftSum p u i

theorem strip_sum {p : Fin m → Plane} {u : Fin m → ℚ}
    (ha : dot a.1 a.1 = 1) (unit : ∀ j, dot (p j).1 (p j).1 = 1)
    (perp : ∀ j, dot (p j).1 a.1 = 0) (hr : ∀ j, 1 ≤ (u j)^2)
    (hc : dot c.1 c.1 = 1) (hca : c.1 ≠ a.1) {i : ℕ} (hi : i ≤ m) :
    let bs := supports a p u i
    tangent (last bs a) (path bs a c) = push bs a (tangent a c + driftSum p u i) := by
  induction i with
  | zero => simp [supports,path,last,push,driftSum]
  | succ i ih =>
    have s := supports_spec ha unit perp hr (show i ≤ m by omega)
    let j : Fin m := ⟨i,hi⟩
    have t := step_in_root _ ha s.2.1 hc hca (unit j) (perp j) (hr j) _ (ih (by omega))
    rw [supports,driftSum]
    simp only [dite_eq_left (show i < m from hi),←add_assoc]
    exact t

theorem drift_perp {p : Fin m → Plane} (perp : ∀ j, dot (p j).1 a.1 = 0)
    (u : Fin m → ℚ) (i : ℕ) : dot (driftSum p u i).1 a.1 = 0 := by
  induction i with
  | zero => simp [driftSum,dot]
  | succ i ih =>
    rw [driftSum]
    split
    · rw [Prod.fst_add,Prod.smul_fst,dot_add,dot_scale,perp,ih];ring
    exact ih

theorem correction {p : Fin m → Plane} {u : Fin m → ℚ}
    (ha : dot a.1 a.1 = 1) (unit : ∀ j, dot (p j).1 (p j).1 = 1)
    (perp : ∀ j, dot (p j).1 a.1 = 0) (hr : ∀ j, 1 ≤ (u j)^2)
    (hn : dot n.1 n.1 = 1) (hp : dot n.1 a.1 = 0) (R : ℚ) {i : ℕ} (hi : i ≤ m) :
    let bs := supports a p u i
    let l := hinges a p u i hi
    tangent (last bs a) (path bs a (fresh R a n)) =
      carryPlanes l ((R/2) • n + driftSum p u i) := by
  have h : dot ((R/2) • n + driftSum p u i).1 a.1 = 0 := by
    rw [Prod.fst_add,Prod.smul_fst,dot_add,dot_scale,hp,drift_perp perp];ring
  have e := strip_sum ha unit perp hr (fresh_unit R ha hn hp) (fresh_ne R ha hn hp) hi
  rw [fresh_tangent R ha hn hp] at e
  exact e.trans ((carry_supports ha unit perp hr hi).2 _ h).symm

#print axioms strip_sum
#print axioms correction
end SaddleMount.Strip.Source
