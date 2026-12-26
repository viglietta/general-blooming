import SolverGram
import SolverPigeon

namespace Bridge.Workspace.Walk
open Finset

def truncateCols (A : ℕ → ℕ → ℤ) (n i j : ℕ) := if j < n then A i j else 0

theorem act_trim (m : ℕ) (A : ℕ → ℕ → ℤ) (n : ℕ) (v : ℕ → ℤ) (i : ℕ)
    (hn : n ≤ 2^m) :
    act m (truncateCols A n) v i = ∑ j ∈ range n, A i j * v j := by
  unfold act
  refine Eq.trans (sum_subset (range_mono hn) ?_).symm ?_
  · intro j _ hj
    simp [truncateCols,mem_range.not.mp hj]
  · exact sum_congr rfl fun j hj => by rw [truncateCols,ite_eq_left (mem_range.mp hj)]

theorem bounded_trim_kernel (m rows n : ℕ) (A : ℕ → ℕ → ℤ)
    (hn : n ≤ 2^m) (lt : rows < n) {H : ℕ}
    (bd : ∀ i < rows, ∀ j < n, (A i j).natAbs ≤ H) :
    ∃ v : ℕ → ℤ, (∀ i < rows, act m (truncateCols A n) v i = 0) ∧
      (∃ j < n, v j ≠ 0) ∧ (∀ j ≥ n, v j = 0) ∧
      ∀ j, (v j).natAbs ≤ (2*n*H+1)^rows := by
  obtain ⟨c,⟨k,nz⟩,size,h⟩ := FiniteDrawing.FiniteZero.small_kernel
    (fun (j : Fin n) (i : Fin rows) => A i j)
    (fun j i => bd i i.isLt j j.isLt) (by simpa using lt)
  let v (j : ℕ) := if hj : j < n then c ⟨j,hj⟩ else 0
  refine ⟨v,?_,⟨k,k.isLt,by simpa [v] using nz⟩,?_,?_⟩
  · intro i hi
    rw [act_trim m A n v i hn,← Fin.sum_univ_eq_sum_range]
    refine Eq.trans ?_ (h ⟨i,hi⟩)
    exact sum_congr rfl fun j _ => by simp [v,Int.mul_comm]
  · intro j hj
    simp [v,Nat.not_lt.mpr hj]
  · intro j
    by_cases hj : j < n
    · simpa [v,hj] using size ⟨j,hj⟩
    · simp [v,hj]

theorem trim_kernel (m rows n : ℕ) (A : ℕ → ℕ → ℤ)
    (hn : n ≤ 2^m) (lt : rows < n) :
    ∃ v : ℕ → ℤ, (∀ i < rows, act m (truncateCols A n) v i = 0) ∧ ∃ j < n, v j ≠ 0 := by
  let entry (p : Fin rows × Fin n) := (A p.1 p.2).natAbs
  have bd (i : ℕ) (hi : i < rows) (j : ℕ) (hj : j < n) :
      (A i j).natAbs ≤ univ.sup entry :=
    le_sup (f:=entry) (mem_univ (⟨i,hi⟩,⟨j,hj⟩))
  obtain ⟨v,h,e,_⟩ := bounded_trim_kernel m rows n A hn lt bd
  exact ⟨v,h,e⟩

#print axioms act_trim
#print axioms bounded_trim_kernel
#print axioms trim_kernel
end Bridge.Workspace.Walk
