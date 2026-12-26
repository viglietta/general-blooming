import SolverKernelMatrix
import SolverPaddingMatrix

namespace Bridge.Workspace.Walk
open Finset

noncomputable def dotReal (n : ℕ) (B : ℕ → ℤ) (v : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range n, (B j : ℝ) * v j

def RealKernel (rows n : ℕ) (A : ℕ → ℕ → ℤ) (B : ℕ → ℤ) : Prop :=
  ∃ v : ℕ → ℝ, (∀ i < rows, dotReal n (A i) v = 0) ∧ dotReal n B v ≠ 0

theorem dotReal_trim (m : ℕ) (A : ℕ → ℕ → ℤ) (n : ℕ) (v : ℕ → ℝ) (i : ℕ)
    (hn : n ≤ 2^m) : dotReal (2^m) (truncateCols A n i) v = dotReal n (A i) v := by
  unfold dotReal
  refine Eq.trans (sum_subset (range_mono hn) ?_).symm ?_
  · intro j _ hj
    simp [truncateCols,mem_range.not.mp hj]
  · exact sum_congr rfl fun j hj => by rw [truncateCols,ite_eq_left (mem_range.mp hj)]

theorem gram_real (m rows : ℕ) (A : ℕ → ℕ → ℤ) (v : ℕ → ℝ)
    (hv : ∀ i < rows, dotReal (2^m) (A i) v = 0) (i : ℕ) :
    dotReal (2^m) (gram rows A i) v = 0 := by
  simp only [dotReal,gram,Int.cast_sum,Int.cast_mul,sum_mul,_root_.mul_assoc]
  rw [sum_comm]
  apply sum_eq_zero
  intro t ht
  rw [← mul_sum]
  exact mul_eq_zero_of_right _ (hv t (mem_range.mp ht))

theorem projection_real (m rows : ℕ) (A : ℕ → ℕ → ℤ) (d : ℕ → ℤ) (r : ℕ)
    (v : ℕ → ℝ) (hv : ∀ i < rows, dotReal (2^m) (A i) v = 0) (i : ℕ) (hi : i < 2^m) :
    dotReal (2^m) (projection m (gram rows A) d r i) v = (d r : ℝ) * v i := by
  let G := gram rows A
  have kill (j : ℕ) : dotReal (2^m) (pow m G (j+1) i) v = 0 := by
    rw [pow]
    simp only [dotReal,mul,Int.cast_sum,Int.cast_mul,sum_mul,_root_.mul_assoc]
    rw [sum_comm]
    apply sum_eq_zero
    intro t _
    rw [← mul_sum]
    exact mul_eq_zero_of_right _ (gram_real m rows A v hv t)
  have exp : dotReal (2^m) (projection m G d r i) v =
      ∑ l ∈ range (r+1), (d l : ℝ) * dotReal (2^m) (pow m G (r-l) i) v := by
    simp only [dotReal,projection,Int.cast_sum,Int.cast_mul,sum_mul,mul_sum,_root_.mul_assoc]
    rw [sum_comm]
  refine exp.trans ?_
  rw [sum_range_succ,sum_eq_zero,zero_add]
  · simp [dotReal,pow,ite_mul,hi]
  · intro l hl
    have := mem_range.mp hl
    rw [show r-l = r-l-1+1 by omega,kill,mul_zero]

theorem kernel_real (m rows : ℕ) (A : ℕ → ℕ → ℤ) (v : ℕ → ℝ)
    (hv : ∀ i < rows, dotReal (2^m) (A i) v = 0) :
    ∃ a : ℝ, a ≠ 0 ∧ ∀ i < 2^m, dotReal (2^m) (kernelMatrix m rows A i) v = a * v i := by
  let d := characteristic m (gram rows A)
  let r := lastNZ d (2^m)
  have nz : d r ≠ 0 := lastNZ_ne _ _ (by simp [d])
  refine ⟨(d r : ℝ),by exact_mod_cast nz,fun i hi => ?_⟩
  refine Eq.trans ?_ (projection_real m rows A d r v hv i hi)
  unfold dotReal
  apply sum_congr rfl
  intro j hj
  simp only [kernelMatrix,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt (mem_range.mp hj),r,d]

def probe (m rows n : ℕ) (A : ℕ → ℕ → ℤ) (B : ℕ → ℤ) (j : ℕ) : ℤ :=
  ∑ i ∈ range n, B i * kernelMatrix m rows (truncateCols A n) i j

def kernelWitness (m rows n : ℕ) (A : ℕ → ℕ → ℤ) (B : ℕ → ℤ) (i : ℕ) : ℤ :=
  kernelMatrix m rows (truncateCols A n) i (lastNZ (probe m rows n A B) (2^m-1))

theorem witness_kernel (m rows n : ℕ) (A : ℕ → ℕ → ℤ) (B : ℕ → ℤ) (hn : n ≤ 2^m) :
    ∀ i < rows, (∑ j ∈ range n, A i j * kernelWitness m rows n A B j) = 0 := by
  intro i hi
  rw [← act_trim m A n _ i hn]
  exact kernel_columns m rows (truncateCols A n) _ i hi

theorem probe_exists (m rows n : ℕ) (A : ℕ → ℕ → ℤ) (B : ℕ → ℤ) (hn : n ≤ 2^m)
    (h : RealKernel rows n A B) : ∃ j < 2^m, probe m rows n A B j ≠ 0 := by
  obtain ⟨v,hv,ne⟩ := h
  let K := kernelMatrix m rows (truncateCols A n)
  obtain ⟨a,ha,act⟩ := kernel_real m rows (truncateCols A n) v
    (fun i hi => (dotReal_trim m A n v i hn).trans (hv i hi))
  by_contra! zero
  apply mul_ne_zero ha ne
  calc
    a * dotReal n B v = ∑ i ∈ range n, (B i : ℝ) * dotReal (2^m) (K i) v := by
      rw [dotReal,mul_sum]
      apply sum_congr rfl
      intro i hi
      rw [show dotReal (2^m) (K i) v = a * v i from act i ((mem_range.mp hi).trans_le hn)]
      exact mul_left_comm _ _ _
    _ = ∑ j ∈ range (2^m), (probe m rows n A B j : ℝ) * v j := by
      simp only [dotReal,probe,Int.cast_sum,Int.cast_mul,mul_sum,sum_mul,_root_.mul_assoc,K]
      rw [sum_comm]
    _ = 0 := sum_eq_zero fun j hj => by rw [zero j (mem_range.mp hj),Int.cast_zero,zero_mul]

theorem witness_iff (m rows n : ℕ) (A : ℕ → ℕ → ℤ) (B : ℕ → ℤ) (hn : n ≤ 2^m) :
    RealKernel rows n A B ↔ (∑ i ∈ range n, B i * kernelWitness m rows n A B i) ≠ 0 := by
  constructor
  · intro h
    obtain ⟨j,hj,ne⟩ := probe_exists m rows n A B hn h
    exact lastNZ_exists (probe m rows n A B) (2^m-1) ⟨j,by omega,ne⟩
  · intro h
    refine ⟨fun j => (kernelWitness m rows n A B j : ℝ),fun i hi => ?_,?_⟩
    · simp only [dotReal, ← Int.cast_mul, ← Int.cast_sum, Int.cast_eq_zero]
      exact witness_kernel m rows n A B hn i hi
    · simp only [dotReal, ← Int.cast_mul, ← Int.cast_sum, ne_eq, Int.cast_eq_zero]
      exact h

#print axioms kernel_real
#print axioms witness_kernel
#print axioms witness_iff
end Bridge.Workspace.Walk
