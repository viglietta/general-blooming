import SolverSmallArcPairs
import SolverSmallArcWrite

noncomputable section
namespace TriangleTree.SmallTest
open Finset Bridge.Workspace Bridge.Workspace.Triangular.BoxCut
open FiniteDrawing.FiniteZero.Thom
open scoped Classical
set_option maxHeartbeats 200000

namespace SweepTest
open SaddleShell (Point)
variable {J ι : Type}

open Complexity FreeNet.Distributed.Twelve.ShellScale.Code
open SaddleKin (V)
open Book.Attach.Backbone (direction)
variable {X : Type} {s : X → Word}
set_option synthInstance.maxSize 512

open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FiniteDrawing.Compile.Serial (Computes)
open Serial (Layout Listed labels)

abbrev Pool (X J : Type) := X → Stroke J → Prop

def Margin (s : X → Word) (F G : Pool X J) :=
  ∃ d : X → ℝ, Scalar s d ∧ ∀ x, 0 < d x ∧
    ∀ p, F x p → ∀ q, G x q → bound p q (d x)

def Batch (s : X → Word) (F : Pool X J) :=
  ∀ (B : X → Type) [∀ x, Layout (B x)] [∀ x, SerialTag (B x)]
    (q : ∀ x, B x → Stroke J), Listed s B → Read s q →
    Margin s F (fun x p₀ => p₀ ∈ Set.range (q x))

def Library (s : X → Word) (F : Pool X J) :=
  ∀ G, Batch s G → Margin s G F

variable {F G H : Pool X J}

theorem bound.mono {p q : Stroke J} {a b : ℝ} (h : bound p q a) (u : b ≤ a) :
    bound p q b := fun k l v x i y j => u.trans (h k l v x i y j)

theorem Margin.union (u : Margin s F G) (v : Margin s F H) :
    Margin s F (fun x p => G x p ∨ H x p) := by
  obtain ⟨a,b,c⟩ := u
  obtain ⟨d,e,f⟩ := v
  refine ⟨_,min_read b e,fun x => ⟨lt_min (c x).1 (f x).1,?_⟩⟩
  rintro p hp q (hq|hq)
  · exact ((c x).2 p hp q hq).mono (min_le_left _ _)
  exact ((f x).2 p hp q hq).mono (min_le_right _ _)

theorem Margin.symm (u : Margin s F G) : Margin s G F := by
  obtain ⟨d,h,w⟩ := u
  refine ⟨d,h,fun x => ⟨(w x).1,?_⟩⟩
  intro p i q j a b k y l z m
  rw [dist_comm]
  exact (w x).2 q j p i b a k.symm z m y l

theorem Library.union (u : Library s F) (v : Library s G) :
    Library s (fun x p => F x p ∨ G x p) :=
  fun H h => (u H h).union (v H h)

theorem library {A : X → Type} [∀ x, Layout (A x)] [∀ x, SerialTag (A x)]
    (p : ∀ x, A x → Stroke J) (a : Listed s A) (u : Read s p) :
    Library s (fun x p₀ => p₀ ∈ Set.range (p x)) :=
  fun _ b => b A p a u

theorem Library.batch [Fintype J] (u : Library s F) : Batch s F := by
  intro A _ _ p a t
  refine (u (fun x p₀ => p₀ ∈ Set.range (p x)) ?_).symm
  intro B _ _ q b v
  obtain ⟨d,r,w⟩ := pairs a b t v
  refine ⟨d,r,fun x => ⟨(w x).1,?_⟩⟩
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
  exact (w x).2 i j

theorem Library.common [Fintype J] (u : Library s F) : Margin s F F := u F u.batch

#print axioms Library.common
#print axioms Library.union

end SweepTest
end TriangleTree.SmallTest
