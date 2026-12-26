import SolverTriangularTensorCoeffRead
import SolverTriangularTensorBatch
import SolverTriangularAxisPad

namespace Bridge.Workspace.Triangular.Tensor.Combined
open Rewrite FiniteDrawing.FiniteZero
open LocalAxis (pad pad_eq axis top d d_le top_le coeff coeffGrid coeff_degree coeff_grid)
noncomputable section

variable {n k M N m E B R : ℕ}

def degree (n M N u j : ℕ) := digits (M+N) u (n+j) % (N+1)

def frame (M : ℕ) (cap : N ≤ 2^m) (c : Fin n → Polar.Table)
    (f : Input k n E B R) (u : ℕ) : Frame k n m E (k*M+M+B) R where
  d := degree n M N u
  e := f.e
  P v j := coeff k M (pad c j) (digits (M+N) u j) 0 v
  Q := f.Q
  S H t j := coeffGrid k M (pad c j) (digits (M+N) u j) 0 H t
  T := f.T
  cap j _ := (Nat.le_of_lt_succ (Nat.mod_lt (digits (M+N) u (n+j)) (Nat.succ_pos N))).trans cap
  bound := f.bound
  left j _ l := (coeff_degree k M (pad c j) (digits (M+N) u j) 0 l).raise
    (Nat.le_add_right _ _)
  right l := (f.degree l).raise (Nat.le_add_left _ _)
  gridP _ _ _ _ := coeff_grid _ _ _ _ _ _ _ _
  gridQ := f.grid

def count (n M N : ℕ) := (M+N+1)^(n+n)

def menu (M : ℕ) (cap : N ≤ 2^m) (c : Fin n → Polar.Table)
    (f : Input k n E B R) : Menu k :=
  Frame.batch (frame M cap c f) (count n M N)

def Actual (M N : ℕ) (c : Fin n → Polar.Table) (z : Fin k → ℝ) (u : ℕ) :=
  ∀ i : Fin n, digits (M+N) u i.val = top M N (c i) z ∧
    degree n M N u i.val = d M N (axis M N (c i) z)

theorem actual (M N : ℕ) (c : Fin n → Polar.Table) (z : Fin k → ℝ) :
    ∃ u < count n M N, Actual M N c z u := by
  let L (j : ℕ) := if j < n then top M N (pad c j) z
    else d M N (axis M N (pad c (j-n)) z)
  have bound (j : ℕ) (_ : j < n+n) : L j < M+N+1 := by
    unfold L
    split
    · exact Nat.lt_succ_of_le ((top_le _ _ _ _).trans (Nat.le_add_right _ _))
    · exact Nat.lt_succ_of_le ((d_le _ _ _).trans (Nat.le_add_left _ _))
  let u := Radix.pack (M+N+1) (n+n) L
  have read (j : ℕ) (hj : j < n+n) : digits (M+N) u j = L j :=
    Radix.get_pack _ _ _ (Nat.succ_pos _) bound j hj
  refine ⟨u,Radix.pack_lt _ _ _ (Nat.succ_pos _) bound,?_⟩
  intro i
  constructor
  · rw [read i.val (by omega)]
    simp only [L,ite_eq_left i.isLt,pad_eq]
  · rw [degree,read (n+i.val) (by omega)]
    have no : ¬n+i.val < n := by omega
    simp only [L,ite_eq_right no,Nat.add_sub_cancel_left,pad_eq]
    exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le (d_le _ _ _))

#print axioms actual
end
end Bridge.Workspace.Triangular.Tensor.Combined
