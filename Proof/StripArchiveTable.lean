import StripArchiveValence
import StripPositiveBuild
import StripPositiveBoth
noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open SaddleShell SaddleShell.DividerMotion SaddleShell.ActualFaces
open FiniteDrawing
open scoped Classical
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {m : ℕ} {J : SingleCut.Instance m} {μ t : ℝ}
  {T : Tree (Tile J) μ t}

open TriangleTree.Book.Jacket.Repaired (Frame)
open ContinuousBlooming.Drawings.Integer (File embed code language)
open ContinuousBlooming.Drawings.Integer.Triangles (solid)

open SaddleMount.Strip.Source (explicit_scale)
open ShellScale (tiny)
open Measured (errorBits goal)
open ContinuousBlooming.Drawings.Integer (embed_ofMesh code_ofMesh)
variable {j l : ℕ}

structure Output (J : SingleCut.Instance m) (f : File) : Prop where
  shape : Certified f
  corners : Corners f
  distinct : ∀ c ∈ f, Unique c
  decoded : FreeNet.Physical.Drawing.decodeFile (code f) = some (embed f)
  size : f.length ≤ 14 * (1 + 2*groups J + Fintype.card (Blade J))
  answer : ∀ r s, language r s (code f) ↔ J.canReverse

theorem Certified.height {f : File} (h : Certified f) :
    ∀ c ∈ f, ∀ v ∈ c, v.2.2.2 = 0 := by
  intro c a v b
  let t := ContinuousBlooming.Drawings.Integer.entry
  have d : c.map t ∈ embed f := List.mem_map_of_mem a
  obtain ⟨i,e⟩ := List.mem_iff_get.mp d
  have k : Binary.coords (t v) ∈ solid f i := by
    change _ ∈ Binary.row ((embed f).get i)
    rw [e,Binary.row,List.mem_toFinset]
    exact List.mem_map_of_mem (List.mem_map_of_mem b)
  have u := h.horizontal i _ k
  change (ExplicitFile.literal v.2.2.2).eval = 0 at u
  rw [ExplicitFile.literal_eval] at u
  exact_mod_cast u

namespace Pattern.Coating
variable {P : Pattern J} (H : P.Coating j) {η δ : ℝ}
  (wd : width μ = rimWidth j) (dp : depth μ = (rimDepth j : ℝ))
  (g : P.assembly.blueprint.Good μ η δ) (L : P.assembly.blueprint.Landing η)
  (B : Archive g.tree) (d : B.X.dock = g.bridge L)

include wd dp d in
theorem checked (h : Fintype.card B.X.layout.Face ≤ 14 * (1 + 2*groups J + Fintype.card (Blade J))) :
    Output J H.output := by
  refine ⟨H.shape wd dp g L B d,?_,H.distinct wd dp g L B d,?_,?_,H.answer wd dp g L B d⟩
  · obtain ⟨q⟩ := H.encoded wd dp g L B d
    exact B.degrees _ q (g.matched P.assembly.complete)
  · rw [output,embed_ofMesh,code_ofMesh]
    exact (ExplicitFile.writer H.file).2.1
  obtain ⟨q⟩ := H.encoded wd dp g L B d
  have c := Fintype.card_congr q.labels
  rw [Fintype.card_fin,embed,List.length_map] at c
  exact c.trans_le h

end Pattern.Coating

theorem Table.result (A : Table J j l) : Output J A.coating.output := by
  let D := A.folded
  let F := D.make A.level
  let a := D.aligned F
  have b := target_budget (F.setup D) (goal (J:=J) (j:=l) le_rfl) (box_le J l) le_rfl
  let L := a.landing b
  obtain ⟨u,w,p,g,o,_,z,_,h,r⟩ := D.both A.level
  let X := A.panelSet.assembly.routing.shell g L
  let R : Archive g.tree := ⟨X,g.physical,g.safe (a.safe b (.inl rfl)),
    g.safe (a.safe b (.inr rfl)),o,z,r⟩
  exact A.coating.checked w p g L R rfl h

#print axioms Table.result
end PairedInteger.Strip.Topology
end
