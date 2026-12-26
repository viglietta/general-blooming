import GateRead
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

variable {i j : ∀ x, Faces (f x)}

open Compile.Indexed (counts slots_poly sample_poly sample_ok)
def dataAt (g : File) (i : Faces g) (k : Fin ((embed g).get i).length) :=
  Binary.coords (((embed g).get i).get k)

theorem items (g : File) (i : Faces g) :
    Finset.univ.image (dataAt g i) = solid g i := by
  ext p
  simp only [FiniteDrawing.Binary.row,solid,Binary.data,Finset.mem_image,Finset.mem_univ,
    true_and,List.mem_toFinset,List.mem_map]
  exact ⟨fun ⟨k,e⟩ => ⟨_,List.get_mem _ k,e⟩,by
    rintro ⟨q,h,e⟩
    obtain ⟨k,rfl⟩ := List.mem_iff_get.mp h
    exact ⟨k,e⟩⟩

theorem samples (g : File) (i : Faces g) (k : Fin ((embed g).get i).length) :
    ∃ p, entry p = ((embed g).get i).get k := by
  have w : (embed g).get i ∈ embed g := List.get_mem _ i
  obtain ⟨r,_,e⟩ := List.mem_map.mp w
  have v := List.get_mem _ k
  obtain ⟨p,_,d⟩ := List.mem_map.mp (show ((embed g).get i).get k ∈ r.map entry from e.symm ▸ v)
  exact ⟨p,d⟩

theorem slots (h : FileRead s f) (u : Index s i) :
    Count s (fun x => ((embed (f x)).get (i x)).length) :=
  ((h.pair u).map slots_poly).change fun x => (counts (embed (f x))).2 (i x)

theorem sampleRead (h : FileRead s f) (u : Index s i)
    {k : ∀ x, Fin ((embed (f x)).get (i x)).length} (a : Index s k) :
    PairedSpot s (fun x => dataAt (f x) (i x) (k x)) := by
  choose p e using fun x => samples (f x) (i x) (k x)
  have r : Computes s (fun x => Binary.encodeSample (entry (p x))) := by
    apply (((h.pair u).pair a).map sample_poly).change
    intro x
    rw [e]
    exact sample_ok _ _ _
  exact ⟨⟨fun x => (p x).1,r.fst,fun x => congrArg (fun z => (Binary.coords z).1) (e x)⟩,
    ⟨fun x => (p x).2,r.snd,fun x => congrArg (fun z => (Binary.coords z).2) (e x)⟩⟩

theorem paired (h : FileRead s f) (u : Index s i) :
    Bag s PairedSpot (fun x => solid (f x) (i x)) :=
  ⟨_,slots h u,fun x => dataAt (f x) (i x),fun x => items (f x) (i x),
    fun v k c w => sampleRead (k:=k) (f:=fun y => f (v y)) (i:=fun y => i (v y))
      (h.lift v c) (u.lift v c) w⟩

theorem folded (h : FileRead s f) (u : Index s i) :
    Bag s Spot (fun x => corners (solid (f x)) (i x)) := by
  obtain ⟨n,b,a,e,r⟩ := paired h u
  refine ⟨n,b,fun x k => (a x k).1,?_,fun v k c w => (r v k c w).1⟩
  intro x
  dsimp only at e ⊢
  rw [corners,←e,Finset.image_image]
  rfl

theorem target (h : FileRead s f) (u : Index s i) :
    Bag s Spot (fun x => targets (solid (f x)) (i x)) := by
  obtain ⟨n,b,a,e,r⟩ := paired h u
  refine ⟨n,b,fun x k => (a x k).2,?_,fun v k c w => (r v k c w).2⟩
  intro x
  dsimp only at e ⊢
  rw [targets,←e,Finset.image_image]
  rfl

end ContinuousBlooming.Drawings.Integer.Gate
end
