import StripSwingSlide
import SolverPairedLanding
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

open FreeNet.Distributed.Twelve.ShellScale.Code.Paired (land)
def rolled (L : SaddleShell.Side) (t : ℝ) (P : Point) : Point :=
  let d := spanLen L.shift t + L.shift - 2*excess L.a L.b L.h P.1 P.2.1
  (P.1+d*L.a,P.2.1+d*L.b,0)

theorem flattened (L : SaddleShell.Side) (t : ℝ) (P : Point) :
    bridgeCoordinates L (rolled L t P) = land L.shift t true (bridgeCoordinates L P) := by
  ext <;> simp [bridgeCoordinates,rolled,excess,FreeNet.Distributed.Twelve.ShellScale.Code.Paired.land]
  · linear_combination (spanLen L.shift t + L.shift - 2*(L.a*P.1+L.b*P.2.1-L.h))*L.unit
  · ring

theorem amount {r t x y h a b : ℝ} (p : 0 < r) (u : 0 < t) :
    spanLen (advance t r) t + advance t r - 2*excess (a/r) (b/r) (h/r) x y =
      2*(t-(a*x+b*y-h)/r^2)*r := by
  rw [SaddleMount.Strip.width_identity p u,advance,excess]
  field_simp
  ring

theorem returned (h : dot a.1 a.1 = 1) (k : dot c.1 c.1 = 1) (e : c.1 ≠ a.1)
    (p : 0 < radius a c) (u : 0 < (t:ℝ)) (y : Vec) :
    lift (turnBack a c t y) = rolled (side t h k e p) t (lift y) := by
  simp only [turnBack,rolled,side,SaddleMount.Strip.shift,amount p u,
    lift,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero,parameters,size,
    ←radius_sq]
  ext <;> field_simp

#print axioms returned
end PairedInteger.Strip.Topology.Swing
end
