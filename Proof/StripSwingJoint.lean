import StripSwingAngle
noncomputable section
namespace PairedInteger.Strip.Topology.Swing
open SaddleShell SaddleShell.DividerMotion
open SaddleMount.EffectivePlane (Plane lift residual)
open SaddleMount.ExplicitNormal (dot)
open Real
open scoped Classical
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
local notation "ip" => SaddleMount.EffectivePlane.inner
variable {F : Point ≃ₜ Point} {v w n m P Q : Point}
open SaddleMount.Strip (world world_front)
variable {a b : Plane} {A B : Original} {K : Joint}

structure Directed (K : Joint) (a b : Plane) : Prop where
  top : ∀ X, residual a X = -(K.frame X).2.1
  lower : ∀ X, residual b X = ip (K.frame X) (sloped K.start)

theorem directed (p : A.Pair B K)
    (ha : A.frame.f = world a) (hb : B.frame.f = world b)
    (ua : dot a.1 a.1 = 1) (ub : dot b.1 b.1 = 1) : Directed K a b := by
  constructor
  · intro X
    obtain ⟨x,rfl⟩ := A.frame.onto X
    have t := congrArg Prod.snd (p.left x)
    change (K.frame (A.frame.f x)).2.1 = x.2.2 at t
    rw [t,ha,world_front ua]
  intro X
  obtain ⟨x,rfl⟩ := A.frame.onto X
  have t := congrArg Prod.snd (p.left x)
  have z := congrArg Prod.fst (p.left x)
  change (K.frame (A.frame.f x)).2.1 = x.2.2 at t
  change (K.frame (A.frame.f x)).1 = (A.side p.i).slack x.1 x.2.1 0 at z
  rw [Seam.on_parent p hb ub]
  simp only [SaddleMount.EffectivePlane.inner,sloped,z,t]
  ring

namespace Directed
variable (d : Directed K a b)
include d

theorem axes : Axis K.frame (lift a.1) down ∧ Axis K.frame (lift b.1) (sloped K.start) := by
  have e (n : Plane) (X Y : Point) : ip (X-Y) (lift n.1) = residual n X - residual n Y := by
    simp [SaddleMount.EffectivePlane.residual,SaddleMount.EffectivePlane.inner];ring
  constructor
  · intro X Y
    rw [e,d.top,d.top]
    simp [SaddleMount.EffectivePlane.inner,down];ring
  intro X Y
  rw [e,d.lower,d.lower]
  simp [SaddleMount.EffectivePlane.inner]
  ring


theorem center {t : ℝ} {P : Point} (r : Bool)
    (u : residual a P = -Joint.dy t r) (v : residual b P = -Joint.dy t r) :
    (K.frame P).1 = K.dx t r ∧ (K.frame P).2.1 = Joint.dy t r := by
  rw [d.top,neg_inj] at u
  rw [d.lower] at v
  simp only [SaddleMount.EffectivePlane.inner,sloped,u,Joint.dy] at v
  refine ⟨?_,u⟩
  apply mul_right_cancel₀ K.initial.sine.ne'
  cases r <;> simp only [Joint.dx,Joint.dy,Bool.false_eq_true,ite_false,ite_true,inset] at v ⊢
  · linarith only [v]
  rw [div_mul_cancel₀ _ K.initial.sine.ne']
  linarith only [v]

theorem rotation {t : ℝ} {o : Vec} (r : Bool)
    (u : residual a (lift o) = -Joint.dy t r) (v : residual b (lift o) = -Joint.dy t r) (x : Vec) :
    lift (SaddleMount.ExplicitNormal.turn o b.1 a.1 x) = K.rotate t r 1 (lift x) := by
  apply K.frame.injective
  obtain ⟨f,g⟩ := d.center r u v
  rw [arithmetic,d.axes.2.swing d.axes.1 K.rigid,opened K.initial,f,g,
    Joint.rotate,K.finish,Homeomorph.apply_symm_apply]

#print axioms rotation
end Directed
end PairedInteger.Strip.Topology.Swing
end
