import SolverBookWinding
import SolverBookVertex
import AcyclicEscape
import KinematicConvex

noncomputable section
namespace TriangleTree.Book.Attach
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleMount.AcyclicStress Finset
open scoped Classical
set_option maxHeartbeats 360000
set_option synthInstance.maxSize 512

open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge
open FiniteDrawing.Compile.Serial (Computes)
open Serial (Layout labels Listed code)

open Balance.Zigzag
open SaddleKin (Side coords point)

section
variable {n : ℕ} (C : Balance.Chain n) (d : Side) (r : ℝ) (j : Cut n)

def page : Face :=
  ⟨coords (vertex C d r (tip j)),coords (vertex C d r (start j)),coords (vertex C d r (stop j))⟩

theorem page_turns (p : 0 < r) :
    let f := page C d r j
    d.base (projected (point f.lo) (point f.apex) (point f.hi)) < 0 :=
  triangle C d p j

theorem page_link (k : Cut n) (e : k.val = j.val+1) :
    let f := page C d r j
    let g := page C d r k
    (g.lo = f.apex ∧ g.hi = f.hi) ∨ (g.lo = f.lo ∧ g.hi = f.apex) := by
  rcases path j k e with h|h
  · left
    simp only [page,h.1,h.2,and_self]
  right
  simp only [page,h.1,h.2,and_self]
end

variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ}
    {E : Ω → Type} [∀ x, Fintype (E x)] [∀ x, Layout (E x)] [∀ x, SerialTag (E x)]
    {G : ∀ x, Incidence (E x) (n x)} {r z : Ω → ℝ}

structure PageData (s : Ω → Word) (f : Ω → Face) : Prop where
  apex : VectorData s (fun x => point (f x).apex)
  lo : VectorData s (fun x => point (f x).lo)
  hi : VectorData s (fun x => point (f x).hi)

theorem Access.page_read (a : Access s G) (d : Side) (S : ∀ x, Space (r x) (n x))
    (b : ∀ x, z x*z x = 1) (u : Scalar s r) (v : Scalar s z)
    (m : Count s n) (j : ∀ x, Cut (n x)) (w : Count s (fun x => (j x).val)) :
    PageData s (fun x => page ((G x).track (S x) (b x)) d (r x) (j x)) := by
  have l : Count s (fun x => start (j x)) := Count.half (Count.add w (Count.const _ 1))
  have t : Count s (fun x => stop (j x)) := Count.sub m (Count.half w)
  have c : Count s (fun x => tip (j x)) :=
    Count.branch (Count.eq (Count.parity w) (Count.const _ 0))
      (Count.add l (Count.const _ 1)) (Count.sub t (Count.const _ 1))
  exact ⟨a.endpoint S b u v c d,a.endpoint S b u v l d,a.endpoint S b u v t d⟩

#print axioms page_turns
#print axioms page_link
#print axioms Access.page_read
end TriangleTree.Book.Attach
