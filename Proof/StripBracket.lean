import StripNominalFlat

noncomputable section
namespace PairedInteger.Strip
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open SaddleMount.Strip.Source (explicit_scale)
open SaddleMount.EffectivePlane (lift R)
open scoped Classical
set_option maxHeartbeats 300000
set_option synthInstance.maxSize 512

open SaddleMount.ExplicitNormal (dot)
open SaddleMount.EffectivePlane (Plane)
open SaddleMount.Strip (value)

open SaddleMount.EffectivePlane (cross inner lift_dot)
open SaddleMount.EffectivePlane (det)
open SaddleMount.ExplicitNormal (dot_comm dot_sub dot_scale)
open SaddleMount.Strip (value)
open SaddleMount.Strip.Source (Z wire sourceRadius radial radial_spec)
open SaddleMount.Strip.Source.Station (supportRaw_eq)

structure Bracket where
  a : Plane
  p : Vec
  q : Vec
  l : Vec
  r : Vec
  x : Vec
  y : Vec

namespace Bracket
variable (z : Bracket)
def b := face z.p (z.q-z.p) (z.x-z.p) (z.l-z.p)
def before := face z.p (z.l-z.p) z.a.1 (z.q-z.p)
def after := face z.q (z.r-z.q) z.a.1 (z.p-z.q)

structure Valid : Prop where
  head : value z.p z.a = 0
  tail : value z.q z.a = 0
  left : value z.l z.a = 0
  right : value z.r z.a = 0
  heightX : value z.x z.a < 0
  heightY : value z.y z.a < 0
  entry : dot (cross (z.q-z.p) (z.l-z.p)) z.a.1 ≠ 0
  exit : dot (cross (z.p-z.q) (z.r-z.q)) z.a.1 ≠ 0
  flat : dot (z.y-z.p) (cross (z.q-z.p) (z.x-z.p)) = 0

theorem Valid.entry_sign {z : Bracket} (v : z.Valid) :
    value z.p z.b = 0 ∧ value z.q z.b = 0 ∧ value z.x z.b = 0 ∧ value z.l z.b < 0 ∧
    value z.p z.before = 0 ∧ value z.l z.before = 0 ∧ value z.q z.before < 0 ∧
    dot z.a.1 z.before.1 = 0 ∧ det z.a z.b z.before ≠ 0 :=
  face_dot v.head v.tail v.left v.heightX v.entry

theorem Valid.on_blade {z : Bracket} (v : z.Valid) (y : Vec)
    (h : dot (y-z.p) (cross (z.q-z.p) (z.x-z.p)) = 0) : value y z.b = 0 := by
  have e := (v.entry_sign).1
  have f : value y z.b = dot (y-z.p) z.b.1 := by rw [value,dot_sub,sub_eq_zero.mp e]
  rw [f,b,face, dot_comm,dot_scale,dot_comm _ (y-z.p),h,mul_zero]

theorem Valid.endpoints {z : Bracket} (v : z.Valid) :
    dot (z.x-z.p) z.a.1 < 0 ∧ dot (z.y-z.q) z.a.1 < 0 ∧
    dot (z.x-z.p) z.b.1 = 0 ∧ dot (z.y-z.q) z.b.1 = 0 := by
  have o := v.entry_sign
  have g := v.on_blade z.y v.flat
  rw [dot_sub,dot_sub,dot_sub,dot_sub,sub_eq_zero.mp v.head,sub_eq_zero.mp v.tail,
    sub_eq_zero.mp o.1,sub_eq_zero.mp o.2.1]
  exact ⟨v.heightX,v.heightY,o.2.2.1,g⟩

theorem Valid.transverse {z : Bracket} (v : z.Valid) {n : Plane} (h : dot (z.q-z.p) n.1 ≠ 0) :
    det z.a z.b n ≠ 0 := by
  have d : dot (z.q-z.p) z.a.1 = 0 := by
    rw [dot_sub,sub_eq_zero.mp v.head,sub_eq_zero.mp v.tail,sub_self]
  have f := mixed d (show dot (z.l-z.p) z.a.1 = 0 by
    rw [dot_sub,sub_eq_zero.mp v.left,sub_eq_zero.mp v.head,sub_self]) (z.x-z.p)
  have k : dot (z.l-z.p) (cross (z.q-z.p) (z.x-z.p)) ≠ 0 := by
    intro g
    rw [g,mul_zero,neg_zero] at f
    exact mul_ne_zero v.entry v.endpoints.1.ne f
  have e (a c : Vec) (u : ℚ) : cross a (u • c) = u • cross a c := by
    ext <;> simp [cross] <;> ring
  rw [show det z.a z.b n = dot (cross z.a.1 z.b.1) n.1 by simp [det,cross,dot];ring,
    b,face,e,vector_triple,d,zero_smul,sub_zero,dot_scale,dot_scale]
  exact mul_ne_zero (neg_ne_zero.mpr k) (mul_ne_zero v.endpoints.1.ne h)

theorem Valid.exit_sign {z : Bracket} (v : z.Valid) :
    value z.q z.after = 0 ∧ value z.r z.after = 0 ∧ value z.p z.after < 0 ∧
    dot z.a.1 z.after.1 = 0 ∧ det z.a z.b z.after ≠ 0 := by
  obtain ⟨_,_,_,_,a,b,c,d,_⟩ := face_dot v.tail v.head v.right v.heightY v.exit
  refine ⟨a,b,c,d,v.transverse ?_⟩
  change value z.q z.after = 0 at a
  change value z.p z.after < 0 at c
  rw [dot_sub,sub_eq_zero.mp a]
  exact (sub_pos.mpr (sub_lt_zero.mp c)).ne'

#print axioms Valid.entry_sign
#print axioms Valid.exit_sign
end Bracket
end PairedInteger.Strip
end
