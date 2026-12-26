import StripSwingBack
noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open FreeNet.Distributed.Twelve.Hinge
open SaddleMount.Strip.Source (explicit_scale wire sourceBits sourceRadius)
open SaddleShell SaddleShell.DividerMotion
open SaddleMount.Strip.Positive (Setup)
open ShellScale (tiny tiny_pos tiny_anti tiny_le_one)
open scoped Classical
set_option maxHeartbeats 520000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {m : ℕ} {J : SingleCut.Instance m} {j k : ℕ} {ε M : ℝ}

open SaddleMount.EffectivePlane (Plane residual lift)
open SaddleMount.ExplicitNormal (dot)
namespace Pattern.Coating
variable {P : Pattern J} (H : P.Coating k) {μ η δ : ℝ}
  (wd : width μ = rimWidth k) (dp : depth μ = (rimDepth k : ℝ))
  (g : P.assembly.blueprint.Good μ η δ)

open SaddleMount.Strip (world)
include wd dp

theorem side_eq (i : Tile J) (e : (P.assembly.surface i).Edge)
    (f : P.assembly.blueprint.hinge i e = none) :
    let r := H.regular i e f
    P.assembly.blueprint.K μ i e =
      SaddleMount.Strip.side (rimDepth k) (H.unit i) r.1 r.2.1 r.2.2 := by
  obtain ⟨u,a,b⟩ := H.regular i e f
  have h := Seam.supports_exact (H.supported i e f) (rimDepth k) (H.unit i) u a b
  apply Swing.eq_side
  intro x y z
  rw [H.side wd dp i e f,h.unique]
  simp only [SaddleShell.Side.slack,zero_mul,add_zero,distance,SaddleMount.Strip.side]
  ring

theorem swung (i : Tile J) (e : (P.assembly.surface i).Edge)
    (f : P.assembly.blueprint.hinge i e = none)
    (u : 0 < depth μ) {z : ℚ} {x : Vec} {y : Point}
    (m : lift x = (P.frame i).f (placed (depth μ) y)) (l : y.2.2 = (z:ℝ)) :
    lift (Swing.slide (H.base i) (H.cut i e) (rimDepth k) z x) =
    (P.frame i).f (pose (P.assembly.blueprint.K μ i e) (depth μ) 0 y) := by
  rw [H.frame,dp] at m
  rw [dp] at u
  rw [H.frame,H.side_eq wd dp i e f,dp]
  have r := H.regular i e f
  exact Swing.slide_ok (H.unit i) r.1 r.2.1 r.2.2 u m l

#print axioms swung
end Pattern.Coating
end PairedInteger.Strip.Topology
end
