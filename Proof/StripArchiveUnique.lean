import StripArchiveDistinct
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

open ContinuousBlooming.Drawings.Integer (vectorOf)
open SaddleShell.ActualFaces

theorem count_record (n : Label g) :
    (H.record (wrap g n)).length = (vertices (B.X.polygon (B.X.names n))).ncard := by
  rcases n with ⟨i,l⟩
  change _ = (vertices (B.X.polygon (B.X.name i l))).ncard
  erw [B.X.polygon_name,g.degree_eq i l]
  have u := ((g.count i).trans (P.assembly.cyclic i).count).symm
  cases l
  · rw [wrap,record,face,List.length_ofFn]
    exact u
  · rw [wrap,record,face,List.length_ofFn]
    exact u
  rfl

include d wd dp in
theorem distinct : ∀ r ∈ H.output, Unique r := by
  intro r hr
  let M := r.map (fun x => Binary.coords (ContinuousBlooming.Drawings.Integer.entry x))
  have h : M ∈ decodeRows (embed H.output) :=
    by simpa only [M,decodeRows,embed,List.map_map,Function.comp_def] using
      (List.mem_map_of_mem (f:=fun l => l.map (fun x =>
        Binary.coords (ContinuousBlooming.Drawings.Integer.entry x))) hr)
  rw [H.correct_rows] at h
  obtain ⟨n,_,e⟩ := List.mem_map.mp h
  have c : Unique M := by
    rw [← e, ← show wrap g (order g n) = n from (order g).symm_apply_apply n]
    exact B.unique H.scaleView _ _ (H.row wd dp g L B d (order g n))
      (by rw [List.length_map];exact H.count_record g B _)
  obtain ⟨a,b,t⟩ := c
  refine ⟨List.Nodup.of_map _ a,List.Nodup.of_map (f:=Binary.point ∘ vectorOf) ?_,
    List.Nodup.of_map (f:=Binary.point ∘ vectorOf) ?_⟩
  · unfold M at b t
    rw [List.map_map] at b ⊢
    exact b
  unfold M at t
  rw [List.map_map] at t ⊢
  exact t

#print axioms distinct
end Pattern.Coating
end PairedInteger.Strip.Topology
end
