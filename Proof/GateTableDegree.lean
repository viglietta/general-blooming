import GateTransport
import GateShellGeo
import StripArchiveTable
import GateInput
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

theorem Archive.extreme (B : Archive T) (U : Frame) {f : File} (q : Same (solid f) (U.rows B.corners))
    (i : Fin (embed f).length) (p : Point) :
    p ∈ Gate.corners (solid f) i ↔ IsCorner (polygon (solid f) i) p := by
  obtain ⟨x,rfl⟩ := U.f.surjective p
  rw [Gate.Transport.member U q,B.image_eq U q,Archive.corner_iff,Gate.Shell.corners_iff]

theorem Output.regular {f : File} (h : Output J f)
    (v : ∀ i p, p ∈ Gate.corners (solid f) i ↔ IsCorner (polygon (solid f) i) p)
    (i : Fin (embed f).length) (p : Point) (hp : p ∈ Gate.corners (solid f) i) :
    Gate.degree (solid f) p = 3 ∨ Gate.degree (solid f) p = 4 := by
  obtain ⟨a,b⟩ := h.corners p ⟨_,(v _ _).mp hp⟩
  have e : {j | p ∈ polygon (solid f) j} =
      (↑(Finset.univ.filter fun j => p ∈ Gate.corners (solid f) j) : Set (Fin (embed f).length)) := by
    ext j
    simp only [Set.mem_ofPred_eq,Finset.mem_coe,Finset.mem_filter,Finset.mem_univ,true_and,v]
    exact ⟨b j,And.left⟩
  rw [e,Set.ncard_coe_finset] at a
  exact a

end PairedInteger.Strip.Topology
end
