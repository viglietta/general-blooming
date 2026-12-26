import SolverCarry

namespace Bridge.Workspace

def sumCol (f : ℕ → ℕ) (m i : ℕ) :=
  ∑ j ∈ Finset.range m, digit (f j) i

theorem sumCol_le (f : ℕ → ℕ) (m i : ℕ) : sumCol f m i ≤ m := by
  calc
    _ ≤ ∑ _j ∈ Finset.range m, (1 : ℕ) :=
      Finset.sum_le_sum fun j _ => digit_le (f j) i
    _ = m := by simp

theorem digit_sum (f : ℕ → ℕ) (m n : ℕ) :
    digit (∑ j ∈ Finset.range m, f j) n = outBit (sumCol f m) n := by
  apply digit_columns _ _ (fun i => ∑ j ∈ Finset.range m, f j / 2^i) (by simp) _ n
  intro i
  unfold sumCol
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun j _ => digit_rec (f j) i)

theorem digit_shift (a k n : ℕ) :
    digit (a*2^k) n = if n < k then 0 else digit a (n-k) := by
  unfold digit
  split
  · rename_i h
    obtain ⟨r,e⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt h)
    have d : a * 2^k = (a * 2^r * 2) * 2^n := by
      rw [e, pow_add, pow_succ]
      ac_rfl
    rw [d,Nat.mul_div_cancel _ (by positivity), Nat.mul_mod_left]
  · rename_i h
    have d : 2^n = 2^k * 2^(n-k) := by rw [← pow_add,Nat.add_sub_of_le (by omega)]
    rw [d, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (by positivity)]

#print axioms digit_sum
#print axioms digit_shift
end Bridge.Workspace
