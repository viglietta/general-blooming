import SolverSmallRow

noncomputable section
namespace TriangleTree.SmallTest
open Finset Bridge.Workspace Bridge.Workspace.Triangular.BoxCut
open FiniteDrawing.FiniteZero.Thom
open scoped Classical
set_option maxHeartbeats 200000

variable {α : Type} {p : α → ℝ}

def total (p : α → ℝ) (l : List α) := (l.map (fun i => 1 / p i)).sum

theorem nonnegative (b : ∀ i, 0 < p i) (l : List α) : 0 ≤ total p l := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih => exact add_nonneg (one_div_pos.mpr (b a)).le ih

theorem component (b : ∀ i, 0 < p i) (l : List α) (i : α) (e : i ∈ l) :
    1 / p i ≤ total p l := by
  induction l with
  | nil => simp at e
  | cons a l ih =>
    rcases List.mem_cons.mp e with rfl|t
    · exact le_add_of_nonneg_right (nonnegative b l)
    exact (ih t).trans (le_add_of_nonneg_left (one_div_pos.mpr (b a)).le)

def below (p : α → ℝ) (l : List α) := 1 / (1 + total p l)

theorem below_pos (b : ∀ i, 0 < p i) (l : List α) : 0 < below p l :=
  one_div_pos.mpr (add_pos_of_pos_of_nonneg one_pos (nonnegative b l))

theorem less (b : ∀ i, 0 < p i) (l : List α) (i : α) (e : i ∈ l) : below p l < p i := by
  have t := one_div_lt_one_div_of_lt (one_div_pos.mpr (b i))
    ((component b l i e).trans_lt (lt_one_add _))
  rwa [one_div_one_div] at t

#print axioms less
end TriangleTree.SmallTest
