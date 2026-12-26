import StripSwingTrace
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

def inward (a : Plane) (x : Vec) : Vec :=
  ((SaddleMount.Strip.chart a x).1,(SaddleMount.Strip.chart a x).2.1,a.2-(SaddleMount.Strip.chart a x).2.2)

def outward (a : Plane) (x : Vec) : Vec :=
  x.1 • U a + x.2.1 • W a + (a.2-x.2.2) • a.1

theorem into (h : dot a.1 a.1 = 1) (x : Vec) :
    world a (lift (inward a x)) = lift x := by
  refine Seam.world_point h x ?_
  simp only [inward,SaddleMount.Strip.value,← SaddleMount.Strip.chart_z h,dot_comm a.1 x,Rat.cast_sub]
  ring

theorem out (a : Plane) (x : Vec) :
    lift (outward a x) = world a (lift x) := by
  ext <;> simp [outward,world,lift]

theorem read (h : dot a.1 a.1 = 1) {x : Vec} {y : Point} (v : lift x = world a y) :
    lift (inward a x) = y := by
  have e := (into h x).trans v
  apply Dock.sq_eq
  rw [← SaddleMount.Strip.world_rigid h,e]
  simp [sqDist]

def parameters (a c : Plane) : Vec :=
  (dot (U a) (tangent a c).1,dot (W a) (tangent a c).1,(tangent a c).2)

def size (a c : Plane) := dot (tangent a c).1 (tangent a c).1

def slide (a c : Plane) (t z : ℚ) (x : Vec) : Vec :=
  let y := inward a x
  let d := z*t/(2*size a c)
  outward a (y.1+d*(parameters a c).1,y.2.1+d*(parameters a c).2.1,0)

def turnBack (a c : Plane) (t : ℚ) (y : Vec) : Vec :=
  let u := parameters a c
  let d := 2*(t-(u.1*y.1+u.2.1*y.2.1-u.2.2)/size a c)
  (y.1+d*u.1,y.2.1+d*u.2.1,0)

#print axioms read
end PairedInteger.Strip.Topology.Swing
end
