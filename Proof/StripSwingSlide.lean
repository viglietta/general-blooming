import StripSwingChart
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
open SaddleMount.Strip (world chart U W tangent radius side radius_sq advance)
open SaddleMount.ExplicitNormal (dot_comm)
variable {a c : Plane} {t : ℚ}

theorem eq_side {L K : SaddleShell.Side}
    (h : ∀ x y z, L.slack x y z = K.slack x y z) : L = K := by
  have a := h 0 0 0
  have b := h 1 0 0
  have c := h 0 1 0
  have d := h 0 0 1
  cases L
  cases K
  simp only [SaddleShell.Side.slack,SaddleShell.Side.mk.injEq] at a b c d ⊢
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [a,b,c,d]

theorem slide_ok (h : dot a.1 a.1 = 1) (k : dot c.1 c.1 = 1) (e : c.1 ≠ a.1)
    (p : 0 < radius a c) (u : 0 < (t:ℝ)) {z : ℚ} {x : Vec} {y : Point}
    (m : lift x = world a (placed t y)) (l : y.2.2 = (z:ℝ)) :
    lift (slide a c t z x) = world a (pose (side t h k e p) t 0 y) := by
  have r := read h m
  have b : ((inward a x).1:ℝ) = y.1 := congrArg Prod.fst r
  have d : ((inward a x).2.1:ℝ) = y.2.1 := congrArg (fun q => q.2.1) r
  have v : gain (SaddleMount.Strip.shift a c t) t 0 = (t:ℝ)/(2*radius a c) := by
    simpa [gain,spanLen,side,SaddleMount.Strip.shift] using SaddleMount.Strip.excess_identity p u
  rw [slide,out]
  apply congrArg (world a)
  simp only [pose,SaddleShell.push,v,l,lift,Rat.cast_add,Rat.cast_mul,Rat.cast_div,
    Rat.cast_ofNat,Rat.cast_zero,b,d,mul_zero,zero_mul,parameters,size,←radius_sq,side]
  ext <;> ring

#print axioms slide_ok
end PairedInteger.Strip.Topology.Swing
end
