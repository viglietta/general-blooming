import SolverAlternating

namespace Bridge.Workspace.SignHash
open Finset

theorem avoids (q n : ℕ) (pos : 0 < q) (small : q < 2^n) :
    ∃ m : ℕ, n+1 ≤ m ∧ m ≤ 2*n+1 ∧ ¬m ∣ q := by
  by_contra! h
  let z : ℤ := ∑ i ∈ range (n+1),
    (-1:ℤ)^i * (Nat.choose n i : ℤ) * ((q / (n+1+i) : ℕ) : ℤ)
  have eq : (z:ℝ) = (q : ℝ) / (modulus n : ℝ) := by
    have alt := alternating n (n+1) (by omega)
    change _ = 1 / (modulus n : ℝ) at alt
    rw [show (q:ℝ)/(modulus n:ℝ) = (q:ℝ)*(1/(modulus n:ℝ)) by ring,
      ← alt,mul_sum]
    unfold z
    rw [Int.cast_sum]
    apply sum_congr rfl
    intro i hi
    have le := mem_range.mp hi
    have dvd := h (n+1+i) (by omega) (by omega)
    rw [Int.cast_mul,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast,
      Int.cast_natCast,Nat.cast_div dvd (by positivity)]
    ring
  have b := small.trans_le (modulus_lower n)
  have hp : (0:ℝ) < modulus n := by exact_mod_cast pos.trans b
  have lo : (0:ℝ) < z := by rw [eq]; positivity
  have hi : (z:ℝ) < 1 := by rw [eq,div_lt_one hp]; exact_mod_cast b
  have lo' : 0 < z := by exact_mod_cast lo
  have hi' : z < 1 := by exact_mod_cast hi
  omega

#print axioms avoids
end Bridge.Workspace.SignHash
