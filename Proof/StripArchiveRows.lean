import StripArchiveFrame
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

open ExplicitFile (Mesh make)
open ContinuousBlooming.Drawings.Integer (embed)
open TriangleTree.Book.Jacket.Repaired (Frame)
namespace Pattern.Coating
variable {P : Pattern J} {k : ℕ} (H : P.Coating k)

theorem correct_rows : decodeRows (embed H.output) =
    (names J).map (fun j => (H.record j).map (unpack H.file)) := by
  rw [output,ContinuousBlooming.Drawings.Integer.embed_ofMesh,decodeRows,(ExplicitFile.writer H.file).2.2.2]
  change ((names J).map H.record).map _ = _
  rw [List.map_map]
  rfl

theorem enumeration : Function.Bijective (names J).get := by
  constructor
  · exact (List.nodup_iff_injective_get.mp (Serial.nodup _))
  intro i
  obtain ⟨n,e⟩ := List.mem_iff_get.mp (Serial.total i)
  exact ⟨n,e⟩

theorem reindex {α : Type} {D : Data α} (e : Name J ≃ α)
    (q : ∀ n, ((H.record n).map (unpack H.file)).toFinset = D (e n)) :
    Nonempty (Same (Paired.contents (decodeRows (embed H.output))) D) := by
  rw [H.correct_rows]
  refine ⟨⟨(finCongr (by simp only [List.length_map])).trans
    ((Equiv.ofBijective _ (enumeration (J:=J))).trans e),?_⟩⟩
  intro i
  unfold Paired.contents
  rw [List.get_eq_getElem,List.getElem_map]
  exact q _

#print axioms reindex
end Pattern.Coating
end PairedInteger.Strip.Topology
end
