import SolverRowBoundDistinct

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open Complexity ConvexUnfolding SaddleShell SaddleShell.DividerMotion FiniteDrawing
open FiniteDrawing.Compile.Serial (Computes)
open SectionF.RegisteredListFold (encodeList)
open scoped Classical
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 512

namespace RowBound
variable {n : ℕ} {I : SingleCut.Instance n} {B : Model I} {d : B.X.layout.Face}
    {l : List (Point × Point)} {L : Matrix} {f : Binary.File}

structure Exact (B : Model I) (d : B.X.layout.Face) (l : List (Point × Point)) : Prop where
  corners : l.toFinset = B.corners d
  length : l.length = (vertices (B.X.polygon d)).ncard

def Certificate (B : Model I) (L : Matrix) : Prop :=
  ∃ e : Fin L.length ≃ B.X.layout.Face, ∀ i, Exact B (e i) (L.get i)

theorem Exact.short (h : Exact B d l) : l.length ≤ 12 :=
  h.length.trans_le (B.geometry.twelve d)

theorem Exact.distinct (h : Exact B d l) : l.Nodup := by
  rw [List.nodup_iff_length_dedup_eq,← List.toFinset_card_of_nodup (List.nodup_dedup l),
    List.toFinset_dedup,h.corners,count,h.length]

theorem Exact.mem (h : Exact B d l) (p : Point × Point) (hp : p ∈ l) :
    p ∈ B.corners d := h.corners ▸ List.mem_toFinset.mpr hp

theorem Exact.both (h : Exact B d l) :
    (l.map Prod.fst).Nodup ∧ (l.map Prod.snd).Nodup :=
  ⟨h.distinct.map_on (fun p a q b => first_unique (h.mem p a) (h.mem q b)),
   h.distinct.map_on (fun p a q b => second_unique (h.mem p a) (h.mem q b))⟩

theorem Certificate.presented (h : Certificate B L) : Presented B L := by
  obtain ⟨e,v⟩ := h
  exact exact_corners ⟨e,fun i => (v i).corners⟩

theorem Certificate.face (h : Certificate B L) (u : l ∈ L) :
    ∃ d, Exact B d l := by
  obtain ⟨e,v⟩ := h
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp u
  exact ⟨e i,v i⟩

theorem Certificate.rows (h : Certificate B (decodeRows f)) :
    ∀ l ∈ f, l.length ≤ 12 ∧ l.Nodup ∧
      (l.map (fun j => (Binary.coords j).1)).Nodup ∧
      (l.map (fun j => (Binary.coords j).2)).Nodup := by
  intro u hu
  obtain ⟨d,a⟩ := h.face (l:=u.map Binary.coords) (List.mem_map.mpr ⟨u,hu,rfl⟩)
  refine ⟨by simpa only [List.length_map] using a.short,
    List.Nodup.of_map (f:=Binary.coords) a.distinct,?_⟩
  simpa only [List.map_map,Function.comp_def] using a.both

#print axioms Certificate.presented
#print axioms Certificate.rows
end RowBound
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
