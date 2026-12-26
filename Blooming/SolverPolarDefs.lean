import SolverGridDefs
import SolverThomInteger

namespace Bridge.Workspace.Polar
open Finset Rewrite
open FiniteDrawing.FiniteZero Thom
noncomputable section

abbrev Table := ℕ → ℕ → ℤ

def grid (D v j : ℕ) : ℝ := (digits D v j : ℝ)
def dot (k : ℕ) (T x : ℕ → ℝ) : ℝ := ∑ i ∈ range k, T i * x i

def row (k M : ℕ) (c : Table) (T : ℕ → ℝ) (b : ℕ) : ℝ :=
  ∑ u ∈ range ((M+1)^k), (c u b : ℝ) * ∏ j ∈ range k, T j ^ digits M u j

def partialRow (k M : ℕ) (c : Table) (T : ℕ → ℝ) (i b : ℕ) : ℝ :=
  ∑ u ∈ range ((M+1)^k), (c u b : ℝ) * (digits M u i : ℝ) *
    ∏ j ∈ range k, T j ^ (digits M u j - (if j = i then 1 else 0))

def H (k M N : ℕ) (c : Table) (r : ℕ) (T : ℕ → ℝ) := jet N (row k M c T) r
def dH (k M N : ℕ) (c : Table) (r : ℕ) (T : ℕ → ℝ) (i : ℕ) :=
  jet N (partialRow k M c T i) r

end
end Bridge.Workspace.Polar
