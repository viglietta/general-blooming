import SolverSmallArcLibrary
import SolverSmallArcPortion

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

def Available (s : X → Word) (P : X → (Stroke J → Prop) → Prop) :=
  ∃ F : Pool X J, Library s F ∧ ∀ x (G : Stroke J → Prop), (∀ t, F x t → G t) → P x G

def ListedMoves (s : X → Word) {A : X → Type} (p : ∀ x, A x → Stroke J) :=
  Available s (fun x G => ∀ i, G (p x i))

variable {P Q : X → (Stroke J → Prop) → Prop} {A : X → Type} {p : ∀ x, A x → Stroke J}

theorem Available.pair (a : Available s P) (b : Available s Q) :
    Available s (fun x G => P x G ∧ Q x G) := by
  obtain ⟨F,d,f⟩ := a
  obtain ⟨H,e,h⟩ := b
  exact ⟨_,d.union e,fun x G m => ⟨f x G (fun t k => m t (.inl k)),
    h x G (fun t k => m t (.inr k))⟩⟩

theorem Available.implies (a : Available s P) (b : ∀ x G, P x G → Q x G) : Available s Q := by
  obtain ⟨F,d,f⟩ := a
  exact ⟨_,d,fun x G m => b x G (f x G m)⟩

theorem Available.portions {P : Portion → X → (Stroke J → Prop) → Prop}
    (a : ∀ b, Available s (P b)) : Available s (fun x G => ∀ b, P b x G) := by
  apply ((a .all).pair ((a .near).pair (a .flat))).implies
  intro x G h b
  cases b
  exacts [h.1,h.2.1,h.2.2]

theorem available [∀ x, Layout (A x)] [∀ x, SerialTag (A x)]
    (e : Listed s A) (h : Read s p) : ListedMoves s p :=
  ⟨_,library p e h,fun _ _ m i => m _ ⟨i,rfl⟩⟩

#print axioms available
#print axioms Available.portions

end SweepTest
end TriangleTree.SmallTest
