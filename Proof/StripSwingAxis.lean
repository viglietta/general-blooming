import StripTopologyCorner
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

def Rigid (F : Point ≃ₜ Point) := ∀ X Y, sqDist (F X) (F Y) = sqDist X Y

def Axis (F : Point ≃ₜ Point) (v w : Point) :=
  ∀ X Y, ip (X-Y) v = ip (F X-F Y) w

def push (X : Point) (t : ℝ) (V : Point) := X+t • V

theorem difference (X Y Z : Point) (t : ℝ) :
    sqDist (push X t v) Y - sqDist (push X t v) Z -
    (sqDist X Y - sqDist X Z) = 2*t*ip (Z-Y) v := by
  simp [sqDist,push,SaddleMount.EffectivePlane.inner]
  ring

theorem unique (A B : Point)
    (h : ∀ y z, sqDist A y - sqDist A z = sqDist B y - sqDist B z) : A = B := by
  have f := h A B
  apply Dock.sq_eq
  unfold sqDist at *
  linarith only [f]

theorem Axis.shift (u : Axis F v w) (r : Rigid F) (P : Point) (t : ℝ) :
    F (push P t v) = push (F P) t w := by
  apply unique
  intro y z
  obtain ⟨Y,rfl⟩ := F.surjective y
  obtain ⟨Z,rfl⟩ := F.surjective z
  have g := (difference (v:=v) P Y Z t).trans
    ((congrArg (fun b => 2*t*b) (u Z Y)).trans (difference (v:=w) (F P) (F Y) (F Z) t).symm)
  unfold Rigid at r
  simp only [r] at g ⊢
  linarith only [g]

theorem Axis.add (u : Axis F v w) (k : Axis F n m) : Axis F (v+n) (w+m) := by
  intro X Y
  have a (x y z : Point) : ip x (y+z) = ip x y + ip x z := by
    simp [SaddleMount.EffectivePlane.inner];ring
  rw [a,u X Y,k X Y,a]

theorem Axis.norm (u : Axis F v w) (r : Rigid F) : ip v v = ip w w := by
  have h := u (push 0 1 v) 0
  rw [u.shift r] at h
  simpa only [push,one_smul,zero_add,sub_zero,add_sub_cancel_left] using h

#print axioms Axis.norm
end PairedInteger.Strip.Topology.Swing
end
