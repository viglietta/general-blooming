import StripNominalHinge

namespace PairedInteger.Strip
open SaddleMount.ExplicitNormal SaddleMount.EffectivePlane
open SaddleMount.Strip (value)

def face (p d g e : Vec) : Plane :=
  let n := (-dot e (cross d g)) • cross d g
  (n,dot p n)

theorem face_plane (p d g e : Vec) :
    value p (face p d g e) = 0 ∧ dot d (face p d g e).1 = 0 ∧
      dot g (face p d g e).1 = 0 ∧ dot e (face p d g e).1 = -(dot e (cross d g))^2 := by
  constructor
  · exact sub_self _
  simp only [face]
  have h (z : Vec) : dot z ((-dot e (cross d g)) • cross d g) =
      -dot e (cross d g) * dot z (cross d g) := by
    rw [dot_comm,dot_scale,dot_comm (cross d g)]
  rw [h,h,h]
  have t : dot d (cross d g) = 0 ∧ dot g (cross d g) = 0 := by
    simp [cross,dot]; constructor <;> ring
  rw [t.1,t.2]
  simp [sq]

theorem vector_triple (a b c : Vec) :
    cross a (cross b c) = dot c a • b - dot b a • c := by
  ext <;> simp [cross,dot] <;> ring

theorem normal_line {a d e : Vec} (da : dot d a = 0) (ea : dot e a = 0) :
    dot (cross d e) a • a = dot a a • cross d e := by
  have g := vector_triple a d e
  rw [ea,da,zero_smul,zero_smul,sub_zero] at g
  have m := vector_triple a a (cross d e)
  rw [g,show cross a 0 = 0 by simp [cross]] at m
  exact sub_eq_zero.mp m.symm

theorem mixed {a d e : Vec} (da : dot d a = 0) (ea : dot e a = 0) (g : Vec) :
    dot (cross d e) a * dot g a = -(dot a a * dot e (cross d g)) := by
  have m := congrArg (fun x => dot x g) (normal_line da ea)
  rw [dot_scale,dot_scale,dot_comm a g] at m
  rw [m,show dot (cross d e) g = -dot e (cross d g) by simp [dot,cross];ring]
  ring

theorem face_test {a d e g : Vec} (p : Vec) (da : dot d a = 0) (ea : dot e a = 0)
    (ga : dot g a < 0) (ne : dot (cross d e) a ≠ 0) :
    let b := face p d g e
    let n := face p e a d
    dot e b.1 < 0 ∧ dot d n.1 < 0 ∧ dot a n.1 = 0 ∧
    dot (cross a b.1) n.1 ≠ 0 := by
  intro b n
  have na : dot d (cross e a) ≠ 0 := by
    rwa [show dot d (cross e a) = dot (cross d e) a by simp [dot,cross]; ring]
  have ka : dot e (cross d g) ≠ 0 := by
    intro h
    have r := mixed da ea g
    rw [h,mul_zero,neg_zero] at r
    exact mul_ne_zero ne ga.ne r
  have nd : dot d n.1 < 0 := (face_plane p e a d).2.2.2.trans_lt (neg_neg_of_pos (sq_pos_of_ne_zero na))
  refine ⟨(face_plane p d g e).2.2.2.trans_lt (neg_neg_of_pos (sq_pos_of_ne_zero ka)),
    nd,(face_plane p e a d).2.2.1,?_⟩
  have r : cross a b.1 = (-dot e (cross d g)) • cross a (cross d g) := by
    unfold b face
    generalize -dot e (cross d g) = u
    ext <;> simp [cross] <;> ring
  rw [r,vector_triple,da,zero_smul,sub_zero,dot_scale,dot_scale]
  exact mul_ne_zero (neg_ne_zero.mpr ka) (mul_ne_zero ga.ne nd.ne)

theorem face_dot {p q x y : Vec} {a : Plane} (hp : value p a = 0) (hq : value q a = 0)
    (hx : value x a = 0) (hy : value y a < 0) (ne : dot (cross (q-p) (x-p)) a.1 ≠ 0) :
    let b := face p (q-p) (y-p) (x-p)
    let n := face p (x-p) a.1 (q-p)
    value p b = 0 ∧ value q b = 0 ∧ value y b = 0 ∧ value x b < 0 ∧
    value p n = 0 ∧ value x n = 0 ∧ value q n < 0 ∧ dot a.1 n.1 = 0 ∧ det a b n ≠ 0 := by
  have v (c : Plane) (m : Vec) (z : value p c = 0) :
      value m c = dot (m-p) c.1 := by
    rw [value,dot_sub,sub_eq_zero.mp z]
  have i := face_test p ((v a q hp).symm.trans hq) ((v a x hp).symm.trans hx)
    ((v a y hp).symm.trans_lt hy) ne
  obtain ⟨u,s,o,_⟩ := face_plane p (q-p) (y-p) (x-p)
  obtain ⟨w,z,_,_⟩ := face_plane p (x-p) a.1 (q-p)
  refine ⟨u,(v _ q u).trans s,(v _ y u).trans o,(v _ x u).trans_lt i.1,w,(v _ x w).trans z,
    (v _ q w).trans_lt i.2.1,i.2.2.1,?_⟩
  have e (b c : Plane) : det a b c = dot (cross a.1 b.1) c.1 := by simp [det,dot,cross]; ring
  rw [e]
  exact i.2.2.2

open Complexity
variable {X : Type} {s : X → Word} {p d g e : X → Vec}

theorem plane_time (P : VecQ s p) (D : VecQ s d) (G : VecQ s g) (E : VecQ s e) :
    PlaneQ s (fun i => face (p i) (d i) (g i) (e i)) := by
  have h := D.cross G
  have n := h.smul (E.dot h).neg
  exact PlaneQ.mk n (P.dot n)

#print axioms face_dot
#print axioms plane_time
end PairedInteger.Strip
