import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorial.BigOperators

namespace Bridge.Workspace
open Finset

def factExp (n p : ℕ) := ∑ j ∈ range n, (j+1).factorization p

theorem factExp_eq (n p : ℕ) : factExp n p = n.factorial.factorization p := by
  rw [Nat.factorial_eq_prod_range_add_one]
  exact (Nat.factorization_prod_apply (fun _ _ => Nat.succ_ne_zero _)).symm

theorem factExp_sq (n p : ℕ) : factExp n p ≤ n^2 := by
  calc
    _ ≤ ∑ _j ∈ range n, n :=
      sum_le_sum fun j hj => (Nat.factorization_lt p (Nat.succ_ne_zero j)).le.trans
        (mem_range.mp hj)
    _ = n^2 := by simp [pow_two]

theorem factExp_bound (n p : ℕ) : factExp n p ≤ (n+1)^2 :=
  (factExp_sq n p).trans (Nat.pow_le_pow_left (Nat.le_succ n) 2)

theorem factExp_zero {n p : ℕ} (lt : n < p) : factExp n p = 0 := by
  apply sum_eq_zero
  intro j hj
  apply Nat.factorization_eq_zero_of_not_dvd
  intro dv
  have := Nat.le_of_dvd (Nat.succ_pos j) dv
  have := mem_range.mp hj
  omega

theorem choose_exponent {n i : ℕ} (h : i ≤ n) (p : ℕ) :
    (n.choose i).factorization p = factExp n p - factExp i p - factExp (n-i) p := by
  have nz := (Nat.choose_pos h).ne'
  simp only [factExp_eq]
  rw [← Nat.choose_mul_factorial_mul_factorial h,
    Nat.factorization_mul (Nat.mul_ne_zero nz (Nat.factorial_ne_zero i))
      (Nat.factorial_ne_zero _),
    Nat.factorization_mul nz (Nat.factorial_ne_zero _),add_apply,add_apply]
  omega

theorem choose_all_factors {n i : ℕ} (h : i ≤ n) :
    n.choose i = ∏ p ∈ range (n+1), p^(factExp n p - factExp i p - factExp (n-i) p) := by
  simp only [← choose_exponent h]
  refine (Nat.prod_primeFactors_pow_factorization (Nat.choose_pos h).ne').trans ?_
  apply prod_subset
  · intro p hp
    rw [mem_range]
    by_contra bad
    have e : (n.choose i).factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
    exact e (by rw [choose_exponent h,factExp_zero (show n < p by omega)]; simp)
  · intro p _ hp
    have e : (n.choose i).factorization p = 0 := Finsupp.notMem_support_iff.mp hp
    rw [e,pow_zero]

theorem choose_factors {n i : ℕ} (h : i ≤ n) :
    n.choose i = ∏ p ∈ range (n+1), if p.Prime then
      p^(factExp n p - factExp i p - factExp (n-i) p) else 1 := by
  refine (choose_all_factors h).trans (prod_congr rfl fun p _ => ?_)
  split
  · rfl
  · rename_i hp
    rw [← choose_exponent h,Nat.factorization_eq_zero_of_not_prime _ hp,pow_zero]

#print axioms factExp_bound
#print axioms choose_all_factors
#print axioms choose_factors
end Bridge.Workspace
