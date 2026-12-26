import StripPositiveLevel

noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Schedule (build)
open SaddleMount.Strip.Source (explicit_scale wire sourceRadius)
open SaddleMount.Strip.Positive
open SaddleMount.EffectivePlane (Plane residual)
open SaddleMount.Strip (world world_front)
open SaddleMount.ExplicitNormal (dot)
open SaddleShell (Point Placement)
open SaddleShell.DividerMotion (Original Initial Joint)
open SaddleKin (V Frame)
open Socket (oldDock oldFrame oldAngle incline stand_unit supportAngle stand_angle
  centerBits center_fit dock_bound hubSide hubPin HingeAt DockAt)
open ShellScale (tiny tiny_pos tiny_anti tiny_le_one)
open scoped Classical
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {m : ℕ} {J : SingleCut.Instance m} {j : ℕ} {ε M : ℝ}
open Measured (errorBits goal)
open SaddleShell.DividerMotion (width depth)
open Real
variable {l : ℕ}

namespace Folded
variable (D : Folded J j (tiny (errorBits J l))) (f : Level J l j)

def make (D : Folded J j (tiny (errorBits J l))) (f : Level J l j) :=
  Classical.choice (D.mount f.room)

theorem both :
    let X := D.make f
    let P := D.pattern X
    ∃ μ, width μ = rimWidth (accuracy J j) ∧ depth μ = (rimDepth (accuracy J j) : ℝ) ∧
      ∃ g : P.assembly.blueprint.Good μ (tiny (reserveBits J)) π,
      let Y := P.assembly.routing.shell g ((D.aligned X).landing
        (target_budget (X.setup D) (goal (J:=J) (j:=l) le_rfl) (box_le J l) le_rfl))
      Valid g.tree.solid g.tree.skin Y.polygon ∧ Y.layout.IsTree ∧ Y.StrictDrawing ∧
      (∀ u, Y.degree u ≤ 12) ∧
      Fintype.card Y.layout.Face ≤ 14 * (1 + 2*groups J + Fintype.card (Blade J)) ∧
      ∀ rule, J.canReverse ↔ Y.snapshot.data.Blooms rule :=
  Pattern.both (D.located (D.make f)) (D.aligned (D.make f)) (D.bent (D.make f))
    le_rfl (box_le J l) le_rfl f.spare.2.2 (D.map _) f.near

#print axioms both
end Folded
end PairedInteger.Strip.Topology
end
