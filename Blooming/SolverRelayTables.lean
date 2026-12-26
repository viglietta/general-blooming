import SolverRelayLaws
import SolverTriangularTrace
import SolverTriangularAxis
import SolverContactRadiusMenu

namespace Bridge.Workspace.Relay
open Complexity FiniteDrawing.FiniteZero Thom Sweep Set LeanCanny.ETR
open Triangular
open Triangular.BoxCut (Site face)
open SectionTerms (locus)
open Emit (ones)
noncomputable section

variable {X : Type} (n : X → ℕ)

structure Tables where
  M : Site n → ℕ
  N : Site n → ℕ
  c : ∀ i : Site n, Fin (n i.1) → Polar.Table
  book : ∀ x, Menu.Book (n x)

variable {n}

namespace Tables
variable (T : Tables n)

def rows (x : X) (i : Fin (n x)) (z : Fin i.val → ℝ) (j : Fin (n x)) :=
  LocalAxis.axis (T.M ⟨x,i⟩) (T.N ⟨x,i⟩) (T.c ⟨x,i⟩ j) z

structure Access (s : X → Word) (T : Tables n) : Prop where
  M : Short (Polar.request s n) T.M
  N : Short (Polar.request s n) T.N
  c : Param.AxisAccess (n:=fun i => n i.1) (Polar.request s n) T.c
  book : Menu.Pages s T.book

structure Covers (T : Tables n) (P : X → Term) (x : X) (i : Fin (n x))
    (z : Fin i.val → ℝ) : Prop where
  live : ∀ j, LocalAxis.Live (T.M ⟨x,i⟩) (T.N ⟨x,i⟩) (T.rows x i z j)
  sample : ∀ v, let K := fiber (face (locus (n x) (P x)) i.isLt.le z) (fun u => u i) v
    ∀ u ∈ K, ∃ y ∈ pathComponentIn K u,
      LocalAxis.Fits (T.M ⟨x,i⟩) (T.N ⟨x,i⟩) (T.rows x i z) v y
  bands : ∀ I : Set ℝ, IsOpen I → (∀ t ∈ I, ¬(T.book x i).Root z t) →
    Regular (face (locus (n x) (P x)) i.isLt.le z) (fun u => u i) I ∧
    LocalAxis.Stable (T.M ⟨x,i⟩) (T.N ⟨x,i⟩) (T.rows x i z) I ∧
    LocalAxis.Joint i.isLt.le (P x) (.var i.val) z (T.M ⟨x,i⟩) (T.N ⟨x,i⟩) (T.rows x i z) I

structure Correct (T : Tables n) (P : X → Term) (a b : ∀ x, Fin (n x) → ℝ) : Prop where
  first : ∀ x, Menu.Trace (T.book x) (a x)
  last : ∀ x, Menu.Trace (T.book x) (b x)
  localData : ∀ x i z, T.Covers P x i z

end Tables
end
end Bridge.Workspace.Relay
