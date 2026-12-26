import SolverSmallSame
import SolverSmallSeparate

noncomputable section
namespace TriangleTree.SmallTest
open Finset Bridge.Workspace Bridge.Workspace.Triangular.BoxCut
open FiniteDrawing.FiniteZero.Thom
open scoped Classical
set_option maxHeartbeats 200000

open Set LeanCanny.ETR
variable {k M N : ℕ} {c : Polar.Table} {P : (Fin k → ℝ) → Set (Fin 1 → ℝ)}

def price (M N : ℕ) (c : Polar.Table) (z : Fin k → ℝ) : ℝ :=
  ∑ a ∈ Finset.range (M+1), ∑ b ∈ Finset.range (N+1), cost M (sectionAt 1 M c a b z)

theorem row_le (z : Fin k → ℝ) {a b : ℕ} (ha : a ≤ M) (hb : b ≤ N) :
    cost M (sectionAt 1 M c a b z) ≤ price M N c z := by
  unfold price
  refine le_trans ?_ (single_le_sum (fun i _ => sum_nonneg (fun j _ => cost_nn _ _))
    (mem_range.mpr (Nat.lt_succ_of_le ha)))
  exact single_le_sum (fun j _ => cost_nn _ _) (mem_range.mpr (Nat.lt_succ_of_le hb))

def safe (M N : ℕ) (c : Polar.Table) (z : Fin k → ℝ) : ℝ :=
  1 / (1 + (price M N c z)^2)

theorem positive (M N : ℕ) (c : Polar.Table) (z : Fin k → ℝ) :
    0 < safe M N c z := by unfold safe; positivity

theorem free (h : Projected 1 k M N c P) (z : Fin k → ℝ)
    {x : ℝ} (m : x ∈ Ioo 0 (safe M N c z)) : line x ∉ frontier (P z) := by
  intro t
  obtain ⟨a,ha,b,hb,⟨i,hi,ne⟩,zero⟩ := h z
  rw [pow_one] at hi
  have e := zero _ t
  rw [reduces] at e
  exact separated ⟨i,Nat.le_of_lt_succ hi,ne⟩ m.1
    ((lt_div_iff₀ (by positivity : 0 < 1 + price M N c z ^ 2)).mp m.2) (row_le z ha hb) e
#print axioms free
end TriangleTree.SmallTest
