import SolverBookOutputWriter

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
open SaddleShell (ContactPolicy)
open FreeNet (SerialTag)

namespace Plan
variable {f g : ∀ x, A x → Face} (W : Plan s A f g)

def listed [∀ x, Serial.Layout (A x)] [∀ x, SerialTag (A x)]
    (h : Serial.Listed s A)
    (u : PageData (Computes.extend s (Serial.labels A)) (fun y => f y.1 y.2))
    (v : PageData (Computes.extend s (Serial.labels A)) (fun y => g y.1 y.2)) :
    Plan s A f g where
  c := Serial.labels A
  l x := Serial.list (A x)
  full _ := ⟨List.nodup_iff_injective_get.mp (Serial.nodup _),
    fun i => List.mem_iff_get.mp (Serial.total i)⟩
  words := h.words
  start := u
  stop := v

theorem rows (x : Ω) (l) (m : l ∈ W.writer.drawing x) :
    ∃ i, l = row (f x i) (g x i) := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
  exact ⟨i,W.record ⟨x,i⟩⟩

include W

theorem machine :
    ∃ u : Word → Word, PolyTime u ∧ ∀ x, ∃ p,
      FreeNet.Physical.Drawing.decodeFile (u (s x)) = some p ∧
      Nonempty (Same (Paired.contents (decodeRows p)) (data (f x) (g x))) ∧
      (∀ l ∈ p, ∃ i, l.map Binary.coords = row (f x i) (g x i)) ∧
      (∀ r : ContactPolicy, ∀ b : Bool, Occurrence.Affine.onWord r b (u (s x)) ↔
        ExplicitFile.feasible (data (f x) (g x)) r b) := by
  obtain ⟨u,k,h⟩ := W.writer.machine
  refine ⟨u,k,fun x => ?_⟩
  obtain ⟨p,e,a⟩ := h x
  have z : Same (Paired.contents (decodeRows p)) (data (f x) (g x)) := by
    rw [a]
    exact W.same x
  refine ⟨p,e,⟨z⟩,?_,fun r b => (Paired.decoder e r b).trans z.equivalent⟩
  intro l m
  apply W.rows x
  rw [← a]
  exact List.mem_map.mpr ⟨l,m,rfl⟩

#print axioms listed
#print axioms machine
end Plan
end TriangleTree.Book.Output
