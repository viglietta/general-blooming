import StripPositiveAssembly
import StripChart

noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Schedule (build)
open SaddleMount.Strip.Source (explicit_scale wire sourceRadius radial radial_spec rootPlane normalBits)
open SaddleMount.Strip.Positive
open SaddleMount.EffectivePlane (Plane R lift inner lift_dot residual)
open SaddleMount.Strip (world world_front)
open SaddleMount.ExplicitNormal (dot)
open SaddleShell (Point Placement Side bridgeCoordinates)
open SaddleKin (V Frame point sm sq sub)
open scoped Classical
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
variable {m : ℕ} {J : SingleCut.Instance m} {ε M : ℝ} {a c : Plane}
  {A : Assembly J} {B : Setup (build J) (explicit_scale J) ε M}

theorem Assembly.Aligned.root_plane (z : A.Aligned B)
    (wf : (A.surface (Scheme.root J)).frame.f = world a) (h : dot a.1 a.1 = 1)
    (P : Point) : (B.chart.basis P).2.1 = -residual a P := by
  obtain ⟨Q,rfl⟩ := (A.surface (Scheme.root J)).frame.onto P
  change ((B.F (Scheme.root J)).basis _).2.1 = _
  rw [z.dock,wf,world_front h,neg_neg]
  rfl

def dockBasis (G : Placement) (s : Side) : DockBasis where
  basis := G.coordinates.trans s.bridgeFrame
  rigid P Q := by
    rw [Homeomorph.trans_apply,Homeomorph.trans_apply,Side.bridgeFrame_rigid]
    exact G.readout_rigid P Q

theorem dockBasis_read (G : Placement) (s : Side) (P : Point) :
    (dockBasis G s).basis (G.f P) = bridgeCoordinates s P := by
  change bridgeCoordinates s (G.readout (G.f P)) = _
  rw [Placement.readout_f]

#print axioms Assembly.Aligned.root_plane
end PairedInteger.Strip.Topology
end
