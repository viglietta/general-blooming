import SolverSmallArcLibrary
import SolverSmallArcDomain
import SolverSmallArcHold
import SolverFanBallBlend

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

open Book.Jacket (Fill.Blend)
open Set

def Covers (A : Set Point) (p : ι → J → Point) :=
  ∀ x ∈ A, ∃ i, x ∈ region (p i) ∧ region (p i) ⊆ A

def Footprint (F : Stroke J → Prop) (A : Set Point) :=
  ∀ x ∈ A, ∃ t, F t ∧ IsCompact (domain t.interval) ∧ x ∈ swept t ∧ swept t ⊆ A

def GapOn (F : Stroke J → Prop) (d : ℝ) :=
  ∀ p, F p → ∀ q, F q → bound p q d

variable {A B : Set Point} {F : Stroke J → Prop} {d : ℝ}

theorem GapOn.apart (h : GapOn F d) (a : Footprint F A) (b : Footprint F B)
    (dis : Disjoint A B) {x y : Point} (u : x ∈ A) (v : y ∈ B) : d ≤ dist x y := by
  obtain ⟨p,i,c,m,l⟩ := a x u
  obtain ⟨q,j,k,n,r⟩ := b y v
  exact h p i q j c k (dis.mono l r) x m y n

variable {p : ι → J → Point}

def traceSet (T : Set ℝ) (E : ℝ → Point → Point) (A : Set Point) :=
  {x | ∃ u ∈ T, ∃ a ∈ A, E u a = x}

theorem Covers.along (h : Covers A p) (T : Set ℝ) (E : ℝ → Point → Point)
    (t : ι → Stroke J) (k : ∀ i, IsCompact (domain (t i).interval))
    (u : ∀ i, swept (t i) = traceSet T E (region (p i))) (f : ∀ i, F (t i)) :
    Footprint F (traceSet T E A) := by
  rintro _ ⟨z,m,x,y,rfl⟩
  obtain ⟨i,j,l⟩ := h x y
  refine ⟨t i,f i,k i,?_⟩
  rw [u]
  refine ⟨⟨z,m,x,j,rfl⟩,?_⟩
  rintro _ ⟨v,b,w,c,rfl⟩
  exact ⟨v,b,w,l c,rfl⟩

theorem Covers.hold (h : Covers A p) (f : ∀ i, F (SweepTest.hold (p i))) :
    Footprint F A := by
  intro x y
  obtain ⟨i,j,l⟩ := h x y
  refine ⟨_,f i,compact_hold _,?_⟩
  rw [held]
  exact ⟨j,l⟩

theorem Covers.map (h : Covers A p) {E : Point → Point} (b : Book.Jacket.Fill.Blend E) :
    Covers (E '' A) (fun i => E ∘ p i) := by
  rintro _ ⟨x,y,rfl⟩
  obtain ⟨i,j,l⟩ := h x y
  refine ⟨i,?_⟩
  rw [region,Set.range_comp,← b.hull]
  exact ⟨⟨x,j,rfl⟩,image_mono l⟩

#print axioms GapOn.apart
#print axioms Covers.along

end SweepTest
end TriangleTree.SmallTest
