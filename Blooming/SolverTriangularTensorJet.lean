import SolverTriangularTensorGap
import SolverTriangularTensorCoeff
import SolverBranchLocal

namespace Bridge.Workspace.Triangular.LocalAxis
open FiniteDrawing.FiniteZero Thom Filter Topology
noncomputable section

variable {k m M N D : ℕ}

def pair (k M : ℕ) (cap : N ≤ 2^m) (c : Polar.Table) (A : ℕ) (le : D ≤ N)
    (r l : ℕ) : Tensor.Frame k 1 m N (k*M+M) (D-r+1) where
  d _ := D-l
  e j _ := j
  P v _ := coeff k M c A l v
  Q := coeff k M c A r
  S H t _ := coeffGrid k M c A l H t
  T := coeffGrid k M c A r
  cap _ _ := (Nat.sub_le _ _).trans (le.trans cap)
  bound _ h _ _ := (Nat.le_of_lt_succ h).trans ((Nat.sub_le _ _).trans le)
  left _ _ := coeff_degree _ _ _ _ _
  right := coeff_degree _ _ _ _ _
  gridP _ _ _ _ := coeff_grid _ _ _ _ _ _ _ _
  gridQ := coeff_grid _ _ _ _ _

variable {cap : N ≤ 2^m} {c : Polar.Table} {z : Fin k → ℝ} {a : ℝ}

theorem pair_good (live : Live M N (axis M N c z)) {l : ℕ}
    (hl : l ≤ d M N (axis M N c z)) (r : ℕ) (cap : N ≤ 2^m) :
    (pair k M cap c (top M N c z) (d_le M N (axis M N c z)) r l).Good z := by
  intro i _
  obtain ⟨t,h⟩ := coeff_live live hl
  exact ⟨t,by simpa only [pair,coeff_append,axis] using h⟩

theorem pair_gap (live : Live M N (axis M N c z)) {l : ℕ}
    (hl : l ≤ d M N (axis M N c z)) (r : ℕ)
    (clear : ¬ (pair k M cap c (top M N c z)
      (d_le M N (axis M N c z)) r l).menu.Root z a) :
    Branch.Gap (d M N (axis M N c z)) (atLevel M (axis M N c z)) a r l := by
  obtain ⟨ε,pos,near⟩ := Tensor.Frame.gap (pair_good live hl r cap) clear
  refine ⟨ε,pos,?_⟩
  filter_upwards [near] with t ht
  intro y root
  apply ht
  refine ⟨fun _ => y,?_,?_⟩
  · intro j _
    simpa only [pair,coeff_append,axis,jet] using root
  · simp only [Tensor.test,pair,coeff_append,axis,jet,Thom.value,Polar.mon,Finset.prod_range_one]

theorem pair_lead (live : Live M N (axis M N c z))
    (clear : ¬ (pair k M cap c (top M N c z)
      (d_le M N (axis M N c z)) 0 0).menu.Root z a) :
    atLevel M (axis M N c z) a (d M N (axis M N c z)) ≠ 0 := by
  have ne := Tensor.Frame.lead_at (pair_good live (Nat.zero_le _) 0 cap) clear 0 Nat.zero_lt_one
  simpa only [pair,coeff_append,axis,Nat.sub_zero,Function.iterate_zero_apply] using ne

#print axioms pair_gap
#print axioms pair_lead
end
end Bridge.Workspace.Triangular.LocalAxis
