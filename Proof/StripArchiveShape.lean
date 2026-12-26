import StripArchiveValid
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
theorem shape : Certified H.output := by
  obtain ⟨q⟩ := H.encoded wd dp g L B d
  refine ⟨H.lengths,?_,B.sharp _ q,B.few _ q,
    ⟨m,J,_,_,g.tree,B.X,H.scaleView,q.labels,B.geometry,B.net,B.image_eq _ q,?_⟩⟩
  · intro a v hv
    rw [q.records,Frame.rows,Finset.mem_image] at hv
    obtain ⟨x,hx,rfl⟩ := hv
    exact H.planar_net g L B d _ hx
  intro i w
  rw [q.records,Frame.rows,Finset.mem_image]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨u,v⟩ := B.pair.mp hx
    exact ⟨_,u,Prod.ext rfl (congrArg H.scaleView.f v)⟩
  rintro ⟨p,hp,rfl⟩
  exact ⟨(p,_),B.pair.mpr ⟨hp,rfl⟩,rfl⟩

#print axioms shape
end Pattern.Coating
end PairedInteger.Strip.Topology
end
