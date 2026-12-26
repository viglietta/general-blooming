import SolverBookOutputMachine

noncomputable section
namespace TriangleTree.Book.Output
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge
open FiniteDrawing.Compile.Serial (Computes)
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList)
open SaddleKin (V coords point)
open TriangleTree.Blade.Joint (Corner Corners)
open Attach (PageData)
open scoped Classical
set_option maxHeartbeats 155000
set_option synthInstance.maxSize 512
variable {Ω : Type} {s : Ω → Word} {A : Ω → Type}

open FiniteDrawing
open Spine

theorem distinct (f : Face) (h : 0 < size f) : [f.apex,f.lo,f.hi].Nodup := by
  have same (p : SaddleShell.Point) : area p p = 0 := by
    simp only [area,Spine.sq,ip,wedge]
    ring
  have a : f.apex ≠ f.lo := by
    intro e
    rw [size,edge,radial,e,same] at h
    exact lt_irrefl _ h
  have b : f.apex ≠ f.hi := by
    intro e
    simp [size,radial,e,area,Spine.sq,ip,wedge] at h
  have c : f.lo ≠ f.hi := by
    intro e
    simp [size,edge,e,area,Spine.sq,ip,wedge] at h
  simp [a,b,c]

theorem exact_three {p q : Face} (u : 0 < size p) (v : 0 < size q)
    {l : List Binary.Sample} (a : l.map Binary.coords = row p q) :
    l.length = 3 ∧ l.Nodup ∧ (l.map (fun j => (Binary.coords j).1)).Nodup ∧
      (l.map (fun j => (Binary.coords j).2)).Nodup := by
  have s := congrArg List.length a
  rw [List.length_map] at s
  have m : ((l.map Binary.coords).map Prod.fst).Nodup := by rw [a]; exact distinct p u
  have n : ((l.map Binary.coords).map Prod.snd).Nodup := by rw [a]; exact distinct q v
  refine ⟨s,List.Nodup.of_map (f:=Binary.coords) (List.Nodup.of_map (f:=Prod.fst) m),?_⟩
  simpa only [List.map_map,Function.comp_def] using And.intro m n

theorem Plan.triangles {f g : ∀ x, A x → Face} (W : Plan s A f g)
    (h : ∀ x i, 0 < size (f x i)) (k : ∀ x i, 0 < size (g x i)) :
    ∃ u : Word → Word, PolyTime u ∧ ∀ x, ∃ p,
      FreeNet.Physical.Drawing.decodeFile (u (s x)) = some p ∧
      Nonempty (Same (Paired.contents (decodeRows p)) (data (f x) (g x))) ∧
      (∀ l ∈ p, l.length = 3 ∧ l.Nodup ∧
        (l.map (fun j => (Binary.coords j).1)).Nodup ∧
        (l.map (fun j => (Binary.coords j).2)).Nodup) ∧
      (∀ r : SaddleShell.ContactPolicy, ∀ b : Bool, Occurrence.Affine.onWord r b (u (s x)) ↔
        ExplicitFile.feasible (data (f x) (g x)) r b) := by
  obtain ⟨u,v,a⟩ := W.machine
  refine ⟨u,v,fun x => ?_⟩
  obtain ⟨p,e,m,d,b⟩ := a x
  refine ⟨p,e,m,?_,b⟩
  intro l t
  obtain ⟨i,j⟩ := d l t
  exact exact_three (h x i) (k x i) j

#print axioms Plan.triangles
end TriangleTree.Book.Output
