import SolverKernelMatrix
import SolverSelect
import SolverPaddingMatrix

namespace Bridge.Workspace.Walk
open Complexity Finset

def nullColumn (m rows n : ℕ) (A : ℕ → ℕ → ℤ) (i : ℕ) :=
  let K := kernelMatrix m rows (truncateCols A n)
  K i (pick K n (2^m))

theorem null_spec (m rows n : ℕ) (A : ℕ → ℕ → ℤ) (hn : n ≤ 2^m) (h : rows < n) :
    (∃ i < n, nullColumn m rows n A i ≠ 0) ∧
    ∀ i < rows, (∑ j ∈ range n, A i j * nullColumn m rows n A j) = 0 := by
  let T := truncateCols A n
  let K := kernelMatrix m rows T
  constructor
  · obtain ⟨v,hv,i,hi,ne⟩ := trim_kernel m rows n A hn h
    exact pick_nonzero K n (2^m) ⟨i,hi,kernel_nonzero m rows T v hv i (hi.trans_le hn) ne⟩
  · intro i hi
    rw [← act_trim m A n _ i hn]
    exact kernel_columns m rows T (pick K n (2^m)) i hi

variable {X : Type} {s : X → Word} {n rows : X → ℕ} {A : X → ℕ → ℕ → ℤ}

theorem Entries.dependence (ha : Entries s A) (hr : Short s rows) (hn : Short s n)
    (lt : ∀ x, rows x < n x) :
    ∃ c : X → ℕ → ℤ, IntFamily s c ∧ ∀ x,
      (∃ j < n x, c x j ≠ 0) ∧
        ∀ i < rows x, (∑ j ∈ range (n x), A x i j * c x j) = 0 := by
  obtain ⟨m,hm,bd⟩ := hn.indexWidth
  let T := fun x => truncateCols (A x) (n x)
  have t : Entries s T := by
    intro Y u x i j hx hi hj
    apply (ExactInt.cond (hj.lt_bit (hn.lift x hx)) (ha x hx hi hj) (ExactInt.const u 0)).change
    intro y
    simp [T,truncateCols]
  let K := fun x => kernelMatrix (m x) (rows x) (T x)
  have k : Entries s K := t.kernel hm hr
  have col := k.pick_column hn (Short.two_pow hm)
  refine ⟨fun x => nullColumn (m x) (rows x) (n x) (A x),?_,
    fun x => null_spec _ _ _ _ (bd x).le (lt x)⟩
  intro Y u x i hx hi
  exact k x hx hi (col.lift x hx)

#print axioms null_spec
#print axioms Entries.dependence
end Bridge.Workspace.Walk
