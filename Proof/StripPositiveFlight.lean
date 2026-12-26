import StripPositiveMount
import StripTopologyVariable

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
open Real
open SaddleShell.DividerMotion (width depth)

namespace Folded
variable (D : Folded J j ε) (X : Mount J j ε M)

def pattern : Pattern J where
  rim := D.rim
  frame := D.frame
  joint := (X.setup D).get (direct _ _)
  matching i l h := (X.sectors h).joined ((X.setup D).frame (direct _ _) l)
    ((X.setup D).initial (direct _ _) l) (D.map _) (D.map _) (D.inside i l h)
    (D.outside i l h) (D.ends i l h)

theorem located : (D.pattern X).located ε := D.near

theorem aligned : (D.pattern X).assembly.Aligned (X.setup D) := by
  apply (D.pattern X).aligned (D.located X)
  · intro i h
    exact ((X.setup D).frame (direct _ _) i).trans ((X.setup D).child h).symm
  · intro i _
    exact (X.setup D).initial (direct _ _) i
  exact D.read

theorem bent : (D.pattern X).assembly.Bent (accuracy J j) := by
  intro i
  have g : ((D.pattern X).assembly.joint i).start = Mount.angle J j i :=
    (X.setup D).initial (direct _ _) i
  rw [g]
  rcases i with p|b
  · exact .inr rfl
  exact .inl (X.blade b).range.2

theorem solid {l : ℕ} (e : ε ≤ tiny (targetBits J l)) (a : 10*box J ≤ M)
    (b : M ≤ 2^capacityBits J l) (c : shellPlaces J l ≤ accuracy J j) :
    let P := D.pattern X
    ∃ μ, width μ = rimWidth (accuracy J j) ∧ depth μ = (rimDepth (accuracy J j) : ℝ) ∧
      ∃ g : P.assembly.blueprint.Good μ (tiny (reserveBits J)) π,
      let Y := P.assembly.routing.shell g ((D.aligned X).landing (target_budget (X.setup D) e a b))
      Valid g.tree.solid g.tree.skin Y.polygon ∧ Y.layout.IsTree ∧ Y.StrictDrawing ∧
      (∀ f, Y.degree f ≤ 12) ∧
      Fintype.card Y.layout.Face ≤ 14 * (1 + 2*groups J + Fintype.card (Blade J)) ∧
      (J.canReverse → ∀ rule, Y.snapshot.data.Blooms rule) :=
  Pattern.solid (D.located X) (D.aligned X) (D.bent X) e a b c

#print axioms solid
end Folded
end PairedInteger.Strip.Topology
end
