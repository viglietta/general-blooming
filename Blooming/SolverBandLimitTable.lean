import SolverBandLimitFactor
import SolverAxisSingle
import SolverPolyInputs

namespace Bridge.Workspace.BandLimit
open FiniteDrawing.FiniteZero.Thom Filter Topology Set
noncomputable section

open Param (BivarNZ Bivariate)
open scoped Classical

def row (M : ℕ) (g : Polar.Table) (b : ℕ) := fromCoeffs M (g b)

def table (g : Polar.Table) (r : ℕ) : Polar.Table := fun b => intDiff (g b) r

def useful (M N : ℕ) (g : Polar.Table) (a : ℝ) (r : ℕ) : Prop :=
  ∃ b < N + 1, (derivative^[r] (row M g b)).eval a ≠ 0

def mark (M N : ℕ) (g : Polar.Table) (a : ℝ) (j : ℕ) : ℤ :=
  if useful M N g a (M-j) then 1 else 0

def order (M N : ℕ) (g : Polar.Table) (a : ℝ) := M - lastNZ (mark M N g a) M

variable {M N r : ℕ} {g : Polar.Table} {a : ℝ}

theorem order_le (M N : ℕ) (g : Polar.Table) (a : ℝ) : order M N g a ≤ M := Nat.sub_le _ _

theorem row_eval (M : ℕ) (g : Polar.Table) (b : ℕ) (a : ℝ) :
    (row M g b).eval a = value M (fun j => (g b j : ℝ)) a := fromCoeffs_value _ _ _

theorem table_eval (hr : r ≤ M) (g : Polar.Table) (b : ℕ) (a : ℝ) :
    (derivative^[r] (row M g b)).eval a =
      value (M-r) (fun j => (table g r b j : ℝ)) a := by
  rw [eval_jet (show natDegree (row M g b) ≤ M from fromCoeffs_degree _ _),
    jet,value,value]
  refine Finset.sum_congr rfl fun j hj => ?_
  have lt := Finset.mem_range.mp hj
  dsimp only [table]
  rw [intDiff_cast,iterate_diff,iterate_diff,row,fromCoeffs,PolyMatrix.block_coeff,
    ite_eq_left (show j+r < M+1 by omega)]

theorem mark_ne (M N : ℕ) (g : Polar.Table) (a : ℝ) (j : ℕ) :
    mark M N g a j ≠ 0 ↔ useful M N g a (M-j) := by
  by_cases h : useful M N g a (M-j) <;> simp [mark,h]

theorem selected (nz : BivarNZ M N g) (a : ℝ) :
    useful M N g a (order M N g a) := by
  obtain ⟨b,hb,j,hj,ne⟩ := nz
  have live : row M g b ≠ 0 := fromCoeffs_ne ⟨j,hj,ne⟩
  have le : natDegree (row M g b) ≤ M := fromCoeffs_degree _ _
  apply (mark_ne M N g a _).mp
  apply lastNZ_exists
  refine ⟨_,Nat.sub_le M (natDegree (row M g b)),(mark_ne _ _ _ _ _).mpr ?_⟩
  rw [Nat.sub_sub_self le]
  exact ⟨b,Nat.lt_succ_of_le hb,top_jet live _⟩

theorem lower (h : r < order M N g a) (b : ℕ) (hb : b ≤ N) :
    (derivative^[r] (row M g b)).eval a = 0 := by
  by_contra ne
  have lt : lastNZ (mark M N g a) M < M-r := by unfold order at h; omega
  apply (mark_ne M N g a (M-r)).mpr _ (lastNZ_high _ _ _ lt (Nat.sub_le _ _))
  rw [Nat.sub_sub_self (h.le.trans (order_le _ _ _ _))]
  exact ⟨b,Nat.lt_succ_of_le hb,ne⟩

theorem table_live (nz : BivarNZ M N g) (a : ℝ) :
    let r := order M N g a
    ∃ b ≤ N, value (M-r) (fun j => (table g r b j : ℝ)) a ≠ 0 := by
  obtain ⟨b,hb,ne⟩ := selected nz a
  exact ⟨b,Nat.le_of_lt_succ hb,by rwa [← table_eval (order_le _ _ _ _)]⟩

#print axioms table_live

end
end Bridge.Workspace.BandLimit
