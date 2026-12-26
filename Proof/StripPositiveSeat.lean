import StripPositiveSocketReady
import StripTopologyPattern

noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleMount.Strip.Positive
open SaddleMount.EffectivePlane (Plane lift residual)
open SaddleMount.Strip (world world_front)
open SaddleShell (Point Placement)
open SaddleShell.DividerMotion (Joint Initial)
open SaddleKin (Frame dot point)
open Real
open scoped Classical
set_option maxHeartbeats 360000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
variable {d m : ℕ} {A B : Plane} {φ : ℝ} {F : Frame} {P : Point}

structure Section (F : Frame) (φ : ℝ) (A B : Plane) : Prop where
  front : baseN F = Socket.ray A
  rear : bladeN F φ = Socket.ray B
  start : dot (Socket.ray A) F.origin = A.2
  stop : dot (Socket.ray B) F.origin = B.2
  positive : 0 < sin φ

namespace Section
variable (s : Section F φ A B)
include s

theorem first (P : Point) : (F.basis P).2.1 = -residual A P := by
  have e := baseN_read F P
  rw [s.front,dot_diff,s.start,Frame.flip] at e
  exact (neg_eq_iff_eq_neg.mp e.symm)

theorem last (P : Point) :
    (Placement.reflected φ (F.basis P)).2.1 = -residual B P := by
  have e := bladeN_read F φ P
  rw [s.rear,dot_diff,s.stop,Frame.flip] at e
  exact neg_eq_iff_eq_neg.mp e.symm

omit s in
theorem relation (P : Point) (φ : ℝ) :
    sin φ * (Placement.reflected φ P).1 - cos φ * (Placement.reflected φ P).2.1 = P.2.1 := by
  simp only [Placement.reflected,SaddleShell.inLeaf]
  linear_combination P.2.1 * sin_sq_add_cos_sq φ

theorem left (e : residual A P = 0) : sin φ * (F.basis P).1 = -residual B P := by
  have z := s.last P
  simp only [Placement.reflected,SaddleShell.inLeaf,s.first,e,neg_zero,zero_mul,sub_zero] at z
  exact (mul_comm _ _).trans z

theorem right (e : residual B P = 0) :
    sin φ * (Placement.reflected φ (F.basis P)).1 = -residual A P := by
  have z := relation (F.basis P) φ
  rw [s.last,s.first,e,neg_zero,mul_zero,sub_zero] at z
  exact z

variable {C : Cycle d} {G : Placement} {k : Fin d}

theorem seat (f : G.f = world A) (a : C.Supported G k B) : C.Seated G k F.basis := by
  have p : SaddleMount.ExplicitNormal.dot A.1 A.1 = 1 := by
    have x : (SaddleMount.ExplicitNormal.dot A.1 A.1:ℝ) = 1 := by
      rw [←SaddleMount.EffectivePlane.lift_dot]
      change SaddleKin.sq (Socket.ray A) = 1
      rw [←s.front,baseN_sq]
    exact_mod_cast x
  have z (i) : residual A (C.spatial G i) = 0 := by rw [Cycle.spatial,f,world_front p,neg_zero]
  constructor
  · intro P
    rw [s.first,f,world_front p,neg_neg]
  · apply mul_left_cancel₀ s.positive.ne'
    rw [s.left (z k),a.first,mul_zero,neg_zero]
  · apply mul_left_cancel₀ s.positive.ne'
    rw [s.left (z (step k)),a.last,mul_zero,neg_zero]
  intro i
  apply le_of_mul_le_mul_left _ s.positive
  rw [s.left (z i),mul_zero]
  exact neg_nonneg.mpr (a.inside i)

theorem attached (f : G.f = world B) (a : C.Supported G k A) :
    C.Seated G k (Placement.reflected φ ∘ F.basis) := by
  have p : SaddleMount.ExplicitNormal.dot B.1 B.1 = 1 := by
    have x : (SaddleMount.ExplicitNormal.dot B.1 B.1:ℝ) = 1 := by
      rw [←SaddleMount.EffectivePlane.lift_dot]
      change SaddleKin.sq (Socket.ray B) = 1
      rw [←s.rear,bladeN_sq]
    exact_mod_cast x
  have z (i) : residual B (C.spatial G i) = 0 := by rw [Cycle.spatial,f,world_front p,neg_zero]
  constructor
  · intro P
    rw [Function.comp_apply,s.last,f,world_front p,neg_neg]
  · apply mul_left_cancel₀ s.positive.ne'
    rw [Function.comp_apply,s.right (z k),a.first,mul_zero,neg_zero]
  · apply mul_left_cancel₀ s.positive.ne'
    rw [Function.comp_apply,s.right (z (step k)),a.last,mul_zero,neg_zero]
  intro i
  apply le_of_mul_le_mul_left _ s.positive
  rw [Function.comp_apply,s.right (z i),mul_zero]
  exact neg_nonneg.mpr (a.inside i)

theorem joined {D : Cycle m} {H : Placement} {l : Fin m} {q : Joint}
    (a : q.frame = F.basis) (b : q.start = φ)
    (u : G.f = world A) (v : H.f = world B)
    (r : C.Supported G k B) (t : D.Supported H l A)
    (e : (C.spatial G k = D.spatial H l ∧ C.spatial G (step k) = D.spatial H (step l)) ∨
      (C.spatial G k = D.spatial H (step l) ∧ C.spatial G (step k) = D.spatial H l)) :
    Cycle.Join C G k D H l q :=
  ⟨by rw [a];exact s.seat u r,by rw [a,b];exact s.attached v t,e⟩

#print axioms joined
end Section
end PairedInteger.Strip.Topology
end
