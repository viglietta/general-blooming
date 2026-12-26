import SolverFanWriteTemplate
import SolverSmallUniform
import SolverSmallVolume

noncomputable section
namespace TriangleTree.Book.Jacket
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity
open FiniteDrawing.Compile.Serial (Computes)
open Serial (labels Listed)
open Output (family)
open scoped Classical
set_option maxHeartbeats 230000
set_option synthInstance.maxSize 512
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 100000

variable {X : Type} {s : X → Word} {n : X → ℕ}

def Allowance (s : X → Word) (Q : X → ℝ → Prop) : Prop :=
  ∃ b : X → ℝ, Scalar s b ∧ ∀ x, 0 < b x ∧ ∀ t, 0 < t → t ≤ b x → Q x t

namespace Allowance
variable {Q D : X → ℝ → Prop} {u : X → ℝ}

theorem of_read (a : Scalar s u) (v : ∀ x, 0 < u x)
    (f : ∀ x t, 0 < t → t ≤ u x → Q x t) : Allowance s Q :=
  ⟨u,a,fun x => ⟨v x,f x⟩⟩

theorem mono (h : Allowance s Q) (v : ∀ x t, Q x t → D x t) : Allowance s D := by
  obtain ⟨b,a,l⟩ := h
  exact ⟨b,a,fun x => ⟨(l x).1,fun t p q => v x t ((l x).2 t p q)⟩⟩

theorem both (h : Allowance s Q) (v : Allowance s D) :
    Allowance s (fun x t => Q x t ∧ D x t) := by
  obtain ⟨b,a,l⟩ := h
  obtain ⟨c,g,m⟩ := v
  refine ⟨_,SmallTest.min_read a g,fun x => ⟨lt_min (l x).1 (m x).1,?_⟩⟩
  intro t p q
  exact ⟨(l x).2 t p (le_min_iff.mp q).1,(m x).2 t p (le_min_iff.mp q).2⟩

theorem small (s : X → Word) :
    Allowance s (fun _ t => t ∈ Set.Ioo (0:ℝ) (1/100)) :=
  of_read ((Scalar.one s).div (Scalar.numeral s 200))
    (fun _ => by norm_num) (fun _ _ p q => ⟨p,q.trans_lt (by norm_num)⟩)

theorem every {A : X → Type} [∀ x, Serial.Layout (A x)] [∀ x, SerialTag (A x)]
    (E : Listed s A) {R : ∀ x, A x → ℝ → Prop}
    (h : Allowance (family s A) (fun y t => R y.1 y.2 t)) :
    Allowance s (fun x t => ∀ i, R x i t) := by
  obtain ⟨b,a,l⟩ := h
  obtain ⟨c,w,z⟩ := SmallTest.bundle (s:=s) (A:=A)
    (r:=fun x i => b ⟨x,i⟩) E (fun x i => (l ⟨x,i⟩).1) a
  exact ⟨c,w,fun x => ⟨(z x).1,fun t p q i =>
    (l ⟨x,i⟩).2 t p (q.trans ((z x).2 i).le)⟩⟩

#print axioms every
#print axioms both
end Allowance
end TriangleTree.Book.Jacket
