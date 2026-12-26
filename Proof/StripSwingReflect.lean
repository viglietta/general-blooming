import StripSwingAxis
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

def mirror (P v X : Point) := push X (-(2 * ip (X-P) v / ip v v)) v

theorem Axis.mirror (u : Axis F v w) (r : Rigid F) (P X : Point) :
    F (Swing.mirror P v X) = Swing.mirror (F P) w (F X) := by
  rw [Swing.mirror,u.shift r,u X P,u.norm r]
  rfl

def swing (P v w X : Point) := mirror P (v+w) (mirror P v X)

theorem Axis.swing (u : Axis F v w) (k : Axis F n m) (r : Rigid F) (P X : Point) :
    F (Swing.swing P v n X) = Swing.swing (F P) w m (F X) := by
  rw [Swing.swing,(u.add k).mirror r,u.mirror r]
  rfl

theorem arithmetic (o a b x : Vec) :
    lift (SaddleMount.ExplicitNormal.turn o a b x) =
      swing (lift o) (lift a) (lift b) (lift x) := by
  have t (q z u : Vec) :
      lift (q + SaddleMount.ExplicitNormal.reflect z (u-q)) = mirror (lift q) (lift z) (lift u) := by
    ext <;> simp [lift,SaddleMount.ExplicitNormal.reflect,mirror,push,SaddleMount.EffectivePlane.inner,dot] <;> ring
  rw [swing,← t,show lift a + lift b = lift (a+b) by ext <;> simp [lift],←t,add_sub_cancel_left]
  rfl

#print axioms arithmetic
end PairedInteger.Strip.Topology.Swing
end
