import GateBounds
import StripArchiveValence
noncomputable section
namespace ContinuousBlooming.Drawings.Integer.Gate
open SaddleShell FiniteDrawing
open scoped Classical
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
open Complexity
open Bridge.Emit (ones)
open FreeNet.Distributed.Twelve.ShellScale.Code (Flag Count)
open FiniteDrawing.Compile.Serial (Computes)
open Triangles (solid)
variable {X Y : Type} {s : X → Word} {t : Y → Word} {n : X → ℕ}

variable {f : X → File}

open PairedInteger.Strip.Topology (Corners)
def CleanRow (l : List Sample) := (l.map Prod.fst).Nodup ∧
    (l.map Prod.snd).Nodup ∧ ∀ p ∈ l, p.2.2.2 = 0

theorem record_clean (g : File) (i : Faces g) (r : List Sample)
    (e : (embed g).get i = r.map entry) (k : CleanRow r) :
    (corners (solid g) i).card = r.length ∧ (targets (solid g) i).card = r.length ∧
      ∀ p ∈ solid g i, p.2.2.2 = 0 := by
  obtain ⟨a,b,c⟩ := k
  have u := a.map atom_injective
  have v := b.map atom_injective
  have t : solid g i = (r.map (fun x => (atom x.1,atom x.2))).toFinset := by
    unfold solid Binary.data
    rw [e,Binary.row,List.map_map]
    rfl
  rw [corners,targets,t]
  refine ⟨?_,?_,?_⟩
  · have z : (r.map (fun x => (atom x.1,atom x.2))).toFinset.image Prod.fst =
        ((r.map Prod.fst).map atom).toFinset := by
      rw [List.toFinset_map,List.toFinset_map,Finset.image_image,List.toFinset_map,Finset.image_image]
      rfl
    rw [z,List.toFinset_card_of_nodup u,List.length_map,List.length_map]
  · have z : (r.map (fun x => (atom x.1,atom x.2))).toFinset.image Prod.snd =
        ((r.map Prod.snd).map atom).toFinset := by
      rw [List.toFinset_map,List.toFinset_map,Finset.image_image,List.toFinset_map,Finset.image_image]
      rfl
    rw [z,List.toFinset_card_of_nodup v,List.length_map,List.length_map]
  intro w hw
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
  change (ExplicitFile.literal p.2.2.2).eval = 0
  rw [ExplicitFile.literal_eval,c p hp,Int.cast_zero]

theorem triangleRows (g : File) (clean : ∀ l ∈ g, l.length = 3 ∧ CleanRow l) :
    ∀ i, rowOK .triangular g i := by
  intro i
  have d : (embed g).get i ∈ embed g := List.get_mem _ _
  obtain ⟨r,hr,e⟩ := List.mem_map.mp d
  obtain ⟨z,h⟩ := clean _ hr
  obtain ⟨a,b,c⟩ := record_clean g i r e.symm h
  unfold rowOK
  rw [←e,List.length_map]
  exact ⟨a,b,c,a.trans z⟩

end ContinuousBlooming.Drawings.Integer.Gate
end
