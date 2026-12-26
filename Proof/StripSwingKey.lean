import StripSwingEnds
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

open Paired (Key bit)
variable {i : Tile J} {f : (g.plate i).Face}

theorem layer_eq (u : Bool) : (layer u:ℝ) = bit u := by cases u <;> simp [layer,bit]

def number (q : Key f) := which (P:=P) i q.edge q.along

theorem world_at (e : (P.assembly.surface i).Edge) (b : Bool) (z : ℝ) :
    EndShift.world (g.plate i).E (g.vertex i e b) (depth μ) z =
      (P.frame i).f (placed (depth μ) ((g.corners i).edge e (bit b) z)) := by
  change (P.frame i).f (EndShift.pos (g.vertex i e b) (depth μ) z) = _
  apply congrArg (P.frame i).f
  cases b <;> simp [EndShift.pos,Blueprint.Good.vertex,bit,Corners.edge,placed] <;> exact ⟨rfl,rfl⟩

include wd dp
theorem at_key (q : Key f) :
    lift (H.pointAt i (number g q) (layer q.high)) =
      (P.frame i).f (placed (depth μ) (q.pos (g.corners i))) := by
  have z := (H.vertex wd dp g i q.edge q.along (layer q.high)).2
  erw [H.alignedCorner i q.edge q.along,world_at g q.edge q.along,layer_eq] at z
  exact z

theorem first_key (q : Key f) :
    lift (H.pointAt i (number g q) (layer q.high)) =
      (q.material (g.corners i)).openAt 1 := by
  rw [H.at_key wd dp g q,Key.start]
  rfl

#print axioms first_key
end Pattern.Coating
end PairedInteger.Strip.Topology
end
