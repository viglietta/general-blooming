import SolverBookOutputCorners
import SolverPairedWriter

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

open FiniteDrawing (Data Same)
open SaddleShell (Point)

def row (a b : Face) : List (Point × Point) :=
  [(a.apex,b.apex),(a.lo,b.lo),(a.hi,b.hi)]

def data {ι : Type} (f g : ι → Face) : Data ι := fun i => (row (f i) (g i)).toFinset

theorem corners {ι : Type} (f g : ι → Face) (h : ∀ i, 0 < Spine.size (f i)) :
    Corners (data f g) id f g := by
  refine ⟨Function.injective_id,?_,?_,?_,h⟩ <;> intro i <;> simp [data,row]

structure Plan (s : Ω → Word) (A : Ω → Type) (f g : ∀ x, A x → Face) where
  c : ∀ x, A x → Word
  l : ∀ x, List (A x)
  full : ∀ x, Function.Bijective (l x).get
  words : Computes s (fun x => encodeList ((l x).map (c x)))
  start : PageData (Computes.extend s c) (fun y => f y.1 y.2)
  stop : PageData (Computes.extend s c) (fun y => g y.1 y.2)

namespace Plan
variable {f g : ∀ x, A x → Face} (W : Plan s A f g)

def writer : Paired.Writer s where
  A := A
  c := W.c
  l := W.l
  K := fun _ => Corner
  d := letter
  m := fun _ => order
  start := fun y c => point (c.get (f y.1 y.2))
  stop := fun y c => point (c.get (g y.1 y.2))
  labels := W.words
  corners := Computes.const _ (encodeList (order.map (fun c => Emit.ones (index c))))
  spatial := extended W.start
  planar := extended W.stop

theorem record (y : Sigma A) : W.writer.panel y = row (f y.1 y.2) (g y.1 y.2) := rfl

def same (x : Ω) : Same (Paired.contents (W.writer.drawing x)) (data (f x) (g x)) := by
  have len : (W.writer.drawing x).length = (W.l x).length := by
    exact List.length_map (fun j => W.writer.panel ⟨x,j⟩)
  refine ⟨(finCongr len).trans (Equiv.ofBijective (W.l x).get (W.full x)),?_⟩
  intro i
  change ((W.writer.drawing x)[i.val]).toFinset = _
  simp only [Paired.Writer.drawing,List.getElem_map]
  rfl

#print axioms writer
#print axioms same
end Plan
end TriangleTree.Book.Output
