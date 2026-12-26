import StripArchiveAnswer
import IntegerTriangleHardShape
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

open ContinuousBlooming.Drawings.Integer.Triangles (solid)
include wd dp d in
theorem encoded : Nonempty (Same (ContinuousBlooming.Drawings.Integer.Triangles.solid H.output) (H.scaleView.rows B.corners)) := by
  obtain ⟨q⟩ := H.same wd dp g L B d
  obtain ⟨u⟩ := ContinuousBlooming.Drawings.Integer.Triangles.unpack (embed H.output)
  exact ⟨⟨u.labels.trans q.labels,fun i => (u.records i).trans (q.records _)⟩⟩

include d in
theorem planar_net (a : B.X.layout.Face) {v : Point × Point} (hv : v ∈ B.corners a) :
    (H.scaleView.f v.2).2.2 = 0 := by
  have h := B.X.flat B.flat (B.corner_point hv)
  rw [← (B.pair.mp hv).2,d] at h
  let R := P.frame (Scheme.root J)
  have e : (g.tree.plate g.tree.hub).E.f (R.readout v.2) = v.2 := R.f_readout v.2
  have z := (g.bridge L).root (R.readout v.2)
  rw [e] at z
  rw [z] at h
  change (R.readout v.2).2.2 = 0 at h
  change (ExplicitFile.common H.file:ℝ) * (R.readout v.2).2.2 = 0
  rw [h,mul_zero]

theorem lengths :
    ∀ c ∈ H.output, 3 ≤ c.length ∧ c.length ≤ 12 := by
  intro c hc
  unfold output ContinuousBlooming.Drawings.Integer.ofMesh file at hc
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
  obtain ⟨n,_,rfl⟩ := List.mem_map.mp hr
  rw [List.length_map]
  exact H.sizes_bound n

#print axioms planar_net
end Pattern.Coating
end PairedInteger.Strip.Topology
end
