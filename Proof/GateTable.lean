import GateTableDegree
import GateRecords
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
open ContinuousBlooming.Drawings.Integer
open ContinuousBlooming.Drawings.Integer.Triangles (solid)
open ShellScale (tiny)
open Measured (errorBits goal)
variable {j l : ℕ}

theorem Output.listed {f : File} (h : Output J f)
    (v : ∀ i p, p ∈ Gate.corners (solid f) i ↔ IsCorner (polygon (solid f) i) p)
    (i : Fin (embed f).length) : Gate.rowOK .bounded f i := by
  have e : (embed f).get i ∈ embed f := List.get_mem _ _
  obtain ⟨r,hr,u⟩ := List.mem_map.mp e
  have k : Gate.CleanRow r :=
    ⟨(h.distinct r hr).2.1,(h.distinct r hr).2.2,h.shape.height r hr⟩
  obtain ⟨a,b,c⟩ := Gate.record_clean f i r u.symm k
  unfold Gate.rowOK
  rw [← u,List.length_map]
  exact ⟨a,b,c,a.trans_le (h.shape.rows r hr).2,h.regular v i⟩

theorem Pattern.Coating.valid {P : Pattern J} (H : P.Coating j)
    {η δ : ℝ} (wd : width μ = rimWidth j) (dp : depth μ = (rimDepth j : ℝ))
    (g : P.assembly.blueprint.Good μ η δ) (L : P.assembly.blueprint.Landing η)
    (B : Archive g.tree) (d : B.X.dock = g.bridge L) (a : Output J H.output) :
    Gate.ConstructionData .bounded H.output := by
  obtain ⟨q⟩ := H.encoded wd dp g L B d
  refine ⟨a.listed (B.extreme H.scaleView q),
    Gate.Transport.geo H.scaleView q (Gate.Shell.geo B),
    Gate.Transport.sphere H.scaleView q ?_,
    Gate.Transport.net H.scaleView q (Gate.Shell.net B)⟩
  exact Gate.Shell.sphere g P.assembly.complete B.folded B.X B.corners (Gate.Shell.corners_iff B)

theorem Table.valid (A : Table J j l) : Gate.ConstructionData .bounded A.coating.output := by
  let D := A.folded
  let F := D.make A.level
  let a := D.aligned F
  have b := target_budget (F.setup D) (goal (J:=J) (j:=l) le_rfl) (box_le J l) le_rfl
  let L := a.landing b
  obtain ⟨u,w,p,g,o,_,z,_,_,r⟩ := D.both A.level
  let X := A.panelSet.assembly.routing.shell g L
  let R : Archive g.tree := ⟨X,g.physical,g.safe (a.safe b (.inl rfl)),
    g.safe (a.safe b (.inr rfl)),o,z,r⟩
  exact A.coating.valid w p g L R rfl A.result

#print axioms Table.valid
end PairedInteger.Strip.Topology
end
