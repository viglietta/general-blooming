import SolverTriangularAxisTerminal
import SolverTriangularRows
import SolverContactRadiusTrim

namespace Bridge.Workspace.Triangular.LocalAxis
open Finset FiniteDrawing.FiniteZero Thom
open Rewrite (digits)
noncomputable section

def head {k : ℕ} (v : Fin (k+1) → ℝ) (j : Fin k) := v j.castSucc

def coeff (k M : ℕ) (c : Polar.Table) (A r : ℕ) (v : Fin (k+1) → ℝ) :=
  diff^[r] (atLevel M (rows M c A (head v)) (v (Fin.last k)))

def simpleGrid (k M : ℕ) (c : Polar.Table) (A H t b : ℕ) :=
  ∑ u ∈ range (M+1), entry k M c A b u H t * (digits H t k : ℤ)^u

def coeffGrid (k M : ℕ) (c : Polar.Table) (A r H t : ℕ) :=
  intDiff (simpleGrid k M c A H t) r

theorem coeff_append {k : ℕ} (M : ℕ) (c : Polar.Table) (A r : ℕ) (z : Fin k → ℝ) (v : ℝ) :
    coeff k M c A r (Menu.append z v) = diff^[r] (atLevel M (rows M c A z) v) := by
  have h : head (Menu.append z v) = z := by funext j; simp [head,Menu.append]
  rw [coeff,h]
  simp [Menu.append]

theorem coeff_grid (k M : ℕ) (c : Polar.Table) (A r H t b : ℕ) :
    coeff k M c A r (Grid.point Fin.val H t) b = (coeffGrid k M c A r H t b : ℝ) := by
  rw [← Menu.append_digits,coeff_append,coeffGrid,intDiff_cast]
  simp only [iterate_diff,atLevel,Thom.value,simpleGrid,entry_eval,Int.cast_sum,
    Int.cast_mul,Int.cast_pow,Int.cast_natCast]

theorem coeff_degree (k M : ℕ) (c : Polar.Table) (A r : ℕ) :
    RowDegree (k*M+M) (coeff k M c A r) := by
  intro j
  let g (u : ℕ) (v : Fin (k+1) → ℝ) := rows M c A (head v) (j+r) u
  have deg (u) : Degree (k*M) (g u) :=
    BoxCut.reindex (BoxCut.section_degree k 1 M c A (j+r) u) Fin.castSucc
  simp only [coeff,iterate_diff]
  exact (degree_value (D:=M) g deg (Fin.last k)).mul (Degree.const _)

theorem coeff_live {M N : ℕ} {g : ℕ → ℕ → ℝ} (live : Live M N g)
    {r : ℕ} (le : r ≤ d M N g) :
    ∃ t, (diff^[r] (atLevel M g t)) (d M N g-r) ≠ 0 := by
  obtain ⟨t,nz⟩ := BoxCut.live (c:=g (d M N g)) (d_live live)
  refine ⟨t,?_⟩
  rw [iterate_diff,Nat.sub_add_cancel le]
  exact mul_ne_zero nz (prod_ne_zero_iff.mpr fun i _ => by positivity)

#print axioms coeff_grid
#print axioms coeff_degree
end
end Bridge.Workspace.Triangular.LocalAxis
