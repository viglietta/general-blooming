import SolverTriangularKernel
import SolverThomSlope

namespace Bridge.Workspace.Triangular
open FiniteDrawing.FiniteZero Finset
noncomputable section

def comp {R : Type} [CommRing R] (d : ℕ) (p : ℕ → R) (i j : ℕ) : R :=
  if i+1 < d then if j = i+1 then p d else 0
  else if i+1 = d then if j < d then -p j else 0 else 0

def vec (d : ℕ) (x : ℝ) (j : ℕ) := if j < d then x^j else 0

def mat (m d E : ℕ) (p q : ℕ → ℝ) (i j : ℕ) :=
  ∑ l ∈ range (E+1), q l * p d ^ (E-l) * power m (comp d p) l i j

def imat (m d E : ℕ) (p q : ℕ → ℤ) (i j : ℕ) :=
  ∑ l ∈ range (E+1), q l * p d ^ (E-l) * Walk.pow m (comp d p) l i j

def castRow (p : ℕ → ℤ) : ℕ → ℝ := fun j => p j

theorem comp_cast (d : ℕ) (p : ℕ → ℤ) :
    comp d (castRow p) = castMat (comp d p) := by
  funext i j
  simp only [castMat,comp,castRow]
  split_ifs <;> simp_all

theorem mat_cast (m d E : ℕ) (p q : ℕ → ℤ) :
    mat m d E (castRow p) (castRow q) = castMat (imat m d E p q) := by
  funext i j
  rw [mat,comp_cast]
  simp only [castMat,imat,Int.cast_sum,Int.cast_mul,Int.cast_pow]
  exact sum_congr rfl fun l _ => by rw [← power_cast]; rfl

variable {m d E : ℕ} {x : ℝ} {p : ℕ → ℝ}

theorem comp_eigen (h : d ≤ 2^m) (root : Thom.value d p x = 0) :
    Eigen m (comp d p) (p d*x) (vec d x) := by
  intro i hi
  rcases lt_trichotomy (i+1) d with lt|eq|gt
  · have le := lt.trans_le h
    rw [sum_eq_single_of_mem (i+1) (mem_range.mpr le)]
    · simp [comp,lt,vec,show i < d by omega,pow_succ]
      ring
    · intro j _ neq
      simp [comp,lt,neq]
  · have a : (∑ j ∈ range (2^m), comp d p i j * vec d x j) = -(∑ j ∈ range d, p j*x^j) := by
      refine Eq.trans (sum_subset (range_mono h) ?_).symm ?_
      · intro j _ hj
        simp [comp,eq,show ¬ j < d from mt mem_range.mpr hj]
      · rw [← sum_neg_distrib]
        exact sum_congr rfl fun j hj => by simp [comp,eq,vec,mem_range.mp hj]
    rw [a]
    rw [Thom.value,sum_range_succ] at root
    have z : -(∑ j ∈ range d, p j*x^j) = p d*x^d := by linarith
    rw [z,← eq,pow_succ]
    simp [vec]
    ring
  · simp [comp,vec,show ¬ i+1 < d by omega,gt.ne',show ¬ i < d by omega]

theorem mat_eigen (h : d ≤ 2^m) (root : Thom.value d p x = 0) (q : ℕ → ℝ) :
    Eigen m (mat m d E p q) (p d ^ E * Thom.value E q x) (vec d x) := by
  intro i hi
  simp only [mat,sum_mul,mul_assoc]
  rw [sum_comm,Thom.value,sum_mul,mul_sum]
  refine sum_congr rfl fun l hl => ?_
  rw [← mul_sum,← mul_sum,(comp_eigen h root).power_eval _ _ hi,mul_pow]
  have e : p d ^ E = p d ^ (E-l) * p d ^ l := by
    rw [← pow_add,Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hl))]
  rw [e]
  ring

#print axioms mat_cast
#print axioms mat_eigen
end
end Bridge.Workspace.Triangular
