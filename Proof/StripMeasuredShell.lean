import StripMeasuredLanding
import StripMeasuredPins
import StripPositiveDock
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

namespace Pattern
open Measured Real
open SaddleMount.EffectivePlane (Plane)
open SaddleMount.Strip (world)

theorem both {P : Pattern J} {B : Setup (build J) (explicit_scale J) ε M} {v : Plane}
    (h : P.located ε) (a : P.assembly.Aligned B) (b : P.assembly.Bent k)
    (d : ε ≤ tiny (errorBits J j)) (l : 10*box J ≤ M)
    (u : M ≤ 2^capacityBits J j) (p : shellPlaces J j ≤ k)
    (f : (P.frame (Scheme.root J)).f = world v)
    (n : Socket.Near (errorBits J j) (datum J) v) :
    ∃ μ, width μ = rimWidth k ∧ depth μ = (rimDepth k : ℝ) ∧
      ∃ g : P.assembly.blueprint.Good μ (tiny (reserveBits J)) π,
      let X := P.assembly.routing.shell g (a.landing (target_budget B (goal d) l u))
      Valid g.tree.solid g.tree.skin X.polygon ∧ X.layout.IsTree ∧ X.StrictDrawing ∧
      (∀ f, X.degree f ≤ 12) ∧
      Fintype.card X.layout.Face ≤ 14 * (1 + 2*groups J + Fintype.card (Blade J)) ∧
      ∀ rule, J.canReverse ↔ X.snapshot.data.Blooms rule := by
  obtain ⟨μ,r,s,g⟩ := Assembly.automatic (P.locatedAt h) b (goal d) p
  refine ⟨μ,r,s,g,a.equivalent g (target_budget B (goal d) l u)
    (Measured.budget B.positive.le d l u) (Measured.pins h l j) (Measured.near h d)
      (Measured.landing u d n ?_)⟩
  intro x hx
  change (B.chart.basis x).2.1 = 0 at hx
  rw [a.root_plane f n.unit x] at hx
  exact neg_eq_zero.mp hx

#print axioms both
end Pattern
end PairedInteger.Strip.Topology
end
