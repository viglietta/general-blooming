import StripArchiveCorners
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
open FiniteDrawing
open TriangleTree.Book.Jacket.Repaired (Frame)
open ContinuousBlooming.Drawings.Integer (embed language code)
variable (L : P.assembly.blueprint.Landing η) (B : Archive g.tree) (d : B.X.dock = g.bridge L)

include d wd dp
theorem same :
    Nonempty (Same (Paired.contents (decodeRows (embed H.output))) (H.scaleView.rows B.corners)) := by
  refine H.reindex ((order g).trans B.X.names) ?_
  intro n
  have q := H.row wd dp g L B d (order g n)
  rw [show wrap g (order g n) = n from (order g).symm_apply_apply n] at q
  exact q

theorem answer (r : ContactPolicy) (s : Bool) :
    language r s (code H.output) ↔ J.canReverse := by
  obtain ⟨q⟩ := H.same wd dp g L B d
  have t := q.equivalent (r:=r) (s:=s)
  rw [output,ContinuousBlooming.Drawings.Integer.embed_ofMesh] at t
  rw [output,Frame.raw,t,H.scaleView.equivalent,B.answer]

#print axioms answer
end Pattern.Coating
end PairedInteger.Strip.Topology
end
