import StripArchiveLists
import StripArchiveRows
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
open ContinuousBlooming.Drawings (Integer.embed Integer.language Integer.code)
variable (L : P.assembly.blueprint.Landing η) (B : Archive g.tree) (d : B.X.dock = g.bridge L)

theorem positions (n : Label g) :
    vertices (B.X.polygon (B.X.names n)) =
      Set.range (fun q : Key n.2 => (q.material (g.corners n.1)).openAt 1) := by
  change vertices (B.X.polygon (B.X.name n.1 n.2)) = _
  erw [B.X.polygon_name]
  exact Key.vertices_eq (g.corners n.1) (g.sized n.1) (fun _ => rfl) (fun _ => rfl) n.2

include d in
theorem destination (n : Label g) (q : Key n.2) :
    let p := q.material (g.corners n.1)
    B.X.net (B.X.names n) (p.openAt 1) = (g.bridge L).net p := by
  rw [←d]
  exact B.X.read_net (i:=n.1) (l:=n.2) (p:=q.material (g.corners n.1)) (q.on _)

include d wd dp
theorem row (n : Label g) :
    ((H.record (wrap g n)).map (unpack H.file)).toFinset =
      H.scaleView.rows B.corners (B.X.names n) := by
  ext v
  rw [List.mem_toFinset,List.mem_map,Frame.rows,Finset.mem_image]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨q,rfl⟩ := (H.listed g n.2 x).mp hx
    let p := q.material (g.corners n.1)
    refine ⟨(p.openAt 1,(g.bridge L).net p),?_,(H.key wd dp g L q).symm⟩
    rw [B.pair,positions]
    exact ⟨⟨q,rfl⟩,(destination g L B d n q).symm⟩
  rintro ⟨p,hp,rfl⟩
  rw [B.pair,positions] at hp
  obtain ⟨⟨q,hq⟩,r⟩ := hp
  refine ⟨H.entry g q,(H.listed g n.2 _).mpr ⟨q,rfl⟩,(H.key wd dp g L q).trans ?_⟩
  exact congrArg H.scaleView.pair (Prod.ext hq ((destination g L B d n q).symm.trans
    ((congrArg (B.X.net (B.X.names n)) hq).trans r.symm)))

#print axioms row
end Pattern.Coating
end PairedInteger.Strip.Topology
end
