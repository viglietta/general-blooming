import SolverPolyDegree
import SolverRealKernel

namespace FiniteDrawing.FiniteZero.Thom.PolyMatrix
open Polynomial Finset Bridge.Workspace.Walk
noncomputable section

def block (n : ℕ) (v : ℕ → ℝ) : Poly :=
  AddMonoidAlgebra.ofCoeff (Finsupp.onFinset (range n) (fun j => if j < n then v j else 0)
    (by intro j hj; exact mem_range.mpr (by by_contra hn; simp [hn] at hj)))

theorem block_coeff (n : ℕ) (v : ℕ → ℝ) (j : ℕ) :
    (block n v).coeff j = if j < n then v j else 0 := rfl

theorem block_support (n : ℕ) (v : ℕ → ℝ) : (block n v).support ⊆ range n := by
  intro j hj
  have ne := mem_support_iff.mp hj
  rw [block_coeff] at ne
  exact mem_range.mpr (by by_contra hn; simp [hn] at ne)

theorem block_eq (n : ℕ) (v : ℕ → ℝ) (p : Poly) (h : p.support ⊆ range n)
    (hv : ∀ j < n, v j = p.coeff j) : block n v = p := by
  ext j
  rw [block_coeff]
  split
  · exact hv _ ‹_›
  · symm
    by_contra ne
    exact ‹¬ j < n› (mem_range.mp (h (mem_support_iff.mpr ne)))

def conv (p : ℕ → ℤ) (i j : ℕ) := if j ≤ i then p (i-j) else 0

theorem convolution (n : ℕ) (v : ℕ → ℝ) (p : ℕ → ℤ) (P : Poly)
    (hp : ∀ j, (p j : ℝ) = P.coeff j) (i : ℕ) :
    (block n v * P).coeff i = dotReal n (conv p i) v := by
  rw [coeff_product,dotReal]
  refine Eq.trans ?_ (sum_subset (block_support n v) ?_)
  · apply sum_congr rfl
    intro j hj
    have lt := mem_range.mp (block_support n v hj)
    rw [block_coeff,ite_eq_left lt]
    by_cases le : j ≤ i
    · rw [sum_eq_single (i-j)]
      · rw [conv,ite_eq_left le,hp,ite_eq_left (Nat.add_sub_of_le le),mul_comm]
      · intro k _ ne
        exact ite_eq_right (by omega)
      · intro hn
        have z : P.coeff (i-j) = 0 := by simpa [mem_support_iff] using hn
        simp [z]
    · rw [conv,ite_eq_right le,Int.cast_zero,zero_mul]
      exact sum_eq_zero fun k _ => ite_eq_right (by omega)
  · intro j hj hn
    have z : (block n v).coeff j = 0 := by simpa [mem_support_iff] using hn
    rw [block_coeff,ite_eq_left (mem_range.mp hj)] at z
    rw [z,mul_zero]

def matrix (I : ℕ) (p q : ℕ → ℤ) (i j : ℕ) :=
  if j < I then conv p i j else conv q i (j-I)

def highRows (I t : ℕ) (p q : ℕ → ℤ) (i j : ℕ) :=
  if t < i then matrix I p q i j else 0

def rightBlock (I J : ℕ) (v : ℕ → ℝ) := block J (fun j => v (I+j))
def result (I J : ℕ) (P Q : Poly) (v : ℕ → ℝ) :=
  block I v * P + rightBlock I J v * Q

theorem matrix_eval (I J : ℕ) (v : ℕ → ℝ) (p q : ℕ → ℤ) (P Q : Poly)
    (hp : ∀ j, (p j : ℝ) = P.coeff j) (hq : ∀ j, (q j : ℝ) = Q.coeff j) (i : ℕ) :
    (result I J P Q v).coeff i = dotReal (I+J) (matrix I p q i) v := by
  rw [result,rightBlock,AddMonoidAlgebra.coeff_add,add_apply,convolution I v p P hp i,convolution J _ q Q hq i]
  unfold dotReal
  rw [sum_range_add]
  congr 1
  · apply sum_congr rfl
    intro j hj
    rw [matrix,ite_eq_left (mem_range.mp hj)]
  · apply sum_congr rfl
    intro j _
    rw [matrix,ite_eq_right (by omega),Nat.add_sub_cancel_left]

theorem high_eval (I J t : ℕ) (v : ℕ → ℝ) (p q : ℕ → ℤ) (P Q : Poly)
    (hp : ∀ j, (p j : ℝ) = P.coeff j) (hq : ∀ j, (q j : ℝ) = Q.coeff j) (i : ℕ) :
    dotReal (I+J) (highRows I t p q i) v =
      if t < i then (result I J P Q v).coeff i else 0 := by
  rw [matrix_eval I J v p q P Q hp hq]
  by_cases h : t < i <;> simp [dotReal,highRows,h]

end
#print axioms convolution
#print axioms matrix_eval
#print axioms high_eval
end FiniteDrawing.FiniteZero.Thom.PolyMatrix
