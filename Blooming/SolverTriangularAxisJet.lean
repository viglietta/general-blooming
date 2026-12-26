import SolverTriangularAxisTop
import SolverBandLimitFactor
import SolverPolyInputs

namespace Bridge.Workspace.Triangular.LocalAxis
open FiniteDrawing.FiniteZero.Thom Finset PolyMatrix BandLimit
noncomputable section

def row (M : ℕ) (c : ℕ → ℝ) := block (M+1) c

def endpoint (M N : ℕ) (g : ℕ → ℕ → ℝ) (r : ℕ) (a b : ℝ) :=
  value N (fun j => jet M (g j) r a) b

variable {M N r : ℕ} {g : ℕ → ℕ → ℝ}

theorem row_degree (M : ℕ) (c : ℕ → ℝ) : natDegree (row M c) ≤ M :=
  degree_iff.mpr (block_support _ _)

theorem row_eval (M : ℕ) (c : ℕ → ℝ) (a : ℝ) :
    (row M c).eval a = value M c a := by
  rw [eval_value (row_degree _ _),value,value]
  refine sum_congr rfl fun j hj => ?_
  rw [row,block_coeff,ite_eq_left (mem_range.mp hj)]

theorem row_jet (hr : r ≤ M) (c : ℕ → ℝ) (a : ℝ) :
    (derivative^[r] (row M c)).eval a = jet M c r a := by
  rw [eval_jet (row_degree _ _),jet,jet,value,value]
  refine sum_congr rfl fun j hj => ?_
  have lt := mem_range.mp hj
  rw [iterate_diff,iterate_diff,row,block_coeff,ite_eq_left (show j+r < M+1 by omega)]

theorem order_exists (live : Live M N g) (a : ℝ) :
    ∃ r ≤ M, (∃ t, endpoint M N g r a t ≠ 0) ∧
      ∀ i < r, ∀ b ≤ N, (derivative^[i] (row M (g b))).eval a = 0 := by
  classical
  obtain ⟨b,hb,u,hu,ne⟩ := live
  have nz : row M (g b) ≠ 0 := by
    intro z
    have e := congrArg (fun p : Poly => p.coeff u) z
    simp [row,block_coeff,hu,ne] at e
  let S := (range (M+1)).filter fun i => ∃ j ≤ N, (derivative^[i] (row M (g j))).eval a ≠ 0
  have mem (i) : i ∈ S ↔ i ≤ M ∧ ∃ j ≤ N, (derivative^[i] (row M (g j))).eval a ≠ 0 := by
    simp [S]
  obtain ⟨r,hr,low⟩ := exists_min_image S id
    ⟨_,(mem _).mpr ⟨row_degree _ (g b),b,hb,top_jet nz a⟩⟩
  obtain ⟨le,j,hj,ok⟩ := (mem r).mp hr
  rw [row_jet le] at ok
  refine ⟨r,le,BoxCut.live (c:=fun l => jet M (g l) r a) ⟨j,hj,ok⟩,?_⟩
  intro i hi t ht
  by_contra bad
  exact hi.not_ge (low i ((mem i).mpr ⟨hi.le.trans le,t,ht,bad⟩))

#print axioms order_exists
end
end Bridge.Workspace.Triangular.LocalAxis
