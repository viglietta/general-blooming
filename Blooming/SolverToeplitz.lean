import SolverLayer
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal

namespace Bridge.Workspace.Walk

def toeplitz (f : ℕ → ℤ) (i j : ℕ) := if i ≤ j then f (j-i) else 0

def coeffs (f : ℕ → ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, j => if j = 0 then 1 else 0
  | n+1, j => ∑ i ∈ Finset.range (j+1), coeffs f n i * f n (j-i)

theorem ordered_toeplitz (m : ℕ) (f : ℕ → ℕ → ℤ) (n j : ℕ) (hj : j < 2^m) :
    ordered m (fun t => toeplitz (f t)) n 0 j = coeffs f n j := by
  induction n generalizing j with
  | zero => simp [ordered,identity,coeffs,eq_comm]
  | succ n ih =>
    rw [ordered,mul,coeffs]
    refine Eq.trans (Finset.sum_subset (Finset.range_mono hj) ?_).symm ?_
    · intro i hi h
      have h' := Finset.mem_range.not.mp h
      simp [toeplitz,show ¬i ≤ j by omega]
    · apply Finset.sum_congr rfl
      intro i hi
      have le := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      simp [toeplitz,le,ih i (le.trans_lt hj)]

def padFamily (A : ℕ → ℕ → ℕ → ℤ) (n t : ℕ) := if t < n then A t else identity

theorem ordered_padFamily (m : ℕ) (A : ℕ → ℕ → ℕ → ℤ) (n r i j : ℕ) (hj : j < 2^m) :
    ordered m (padFamily A n) r i j = ordered m A (min r n) i j := by
  induction r generalizing j with
  | zero => simp [ordered]
  | succ r ih =>
    rw [ordered,padFamily]
    by_cases h : r < n
    · rw [min_eq_left (Nat.succ_le_of_lt h),ordered,mul,mul]
      simp only [h,↓reduceIte]
      apply Finset.sum_congr rfl
      intro t ht
      rw [ih t (Finset.mem_range.mp ht),min_eq_left h.le]
    · have e := le_of_not_gt h
      simp [h,mul,identity,mul_ite,hj,ih j hj,min_eq_right e,min_eq_right (e.trans (Nat.le_succ r))]

theorem pow_layer_ordered (m k : ℕ) (A : ℕ → ℕ → ℕ → ℤ) (n i j : ℕ)
    (hn : n ≤ 2^k) (hi : i < 2^m) (hj : j < 2^m) :
    pow (m+k) (layer m k (padFamily A n)) (2^k) i j = ordered m A n i j := by
  rw [pow_layer _ _ _ _ _ hi hj,ordered_padFamily _ _ _ _ _ _ hj,min_eq_right hn]

theorem pow_layer_toeplitz (m k : ℕ) (f : ℕ → ℕ → ℤ) (n j : ℕ)
    (hn : n ≤ 2^k) (hj : j < 2^m) :
    pow (m+k) (layer m k (padFamily (fun t => toeplitz (f t)) n)) (2^k) 0 j = coeffs f n j := by
  rw [pow_layer_ordered _ _ _ _ _ _ hn (Nat.two_pow_pos _) hj,ordered_toeplitz _ _ _ _ hj]

theorem coeffs_congr {f g : ℕ → ℕ → ℤ} {n j : ℕ}
    (h : ∀ t < n, ∀ i ≤ j, f t i = g t i) : coeffs f n j = coeffs g n j := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [coeffs,coeffs]
    apply Finset.sum_congr rfl
    intro i hi
    have le := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [ih (j:=i) (fun t ht k hk => h t (by omega) k (hk.trans le)),
      h n (Nat.lt_succ_self _) (j-i) (Nat.sub_le _ _)]

theorem coeffs_prod (P : ℕ → Polynomial ℤ) (n j : ℕ) :
    coeffs (fun t i => (P t).coeff i) n j = (∏ t ∈ Finset.range n, P t).coeff j := by
  induction n generalizing j with
  | zero => rw [coeffs,Finset.prod_range_zero,Polynomial.coeff_one]
  | succ n ih =>
    rw [coeffs,Finset.prod_range_succ,
      AddMonoidAlgebra.coeff_mul_antidiag _ _ _ (Finset.antidiagonal j)
        (fun {_} => Finset.mem_antidiagonal),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact Finset.sum_congr rfl (fun i _ => congrArg (fun a => a * (P n).coeff (j-i)) (ih i))

theorem pow_layer_prod (m k : ℕ) (P : ℕ → Polynomial ℤ) (n j : ℕ)
    (hn : n ≤ 2^k) (hj : j < 2^m) :
    pow (m+k) (layer m k (padFamily (fun t => toeplitz (fun i => (P t).coeff i)) n))
      (2^k) 0 j = (∏ t ∈ Finset.range n, P t).coeff j := by
  rw [pow_layer_toeplitz _ _ (fun t i => (P t).coeff i) _ _ hn hj,coeffs_prod]

#print axioms coeffs_prod
#print axioms pow_layer_prod
#print axioms ordered_toeplitz
#print axioms pow_layer_ordered
#print axioms pow_layer_toeplitz
end Bridge.Workspace.Walk
