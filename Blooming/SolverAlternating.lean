import SolverDegree
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Bridge.Workspace

private noncomputable def summand (n s i : ℕ) : ℝ :=
  (-1:ℝ)^i * (Nat.choose n i : ℝ) / ((s+i:ℕ):ℝ)

private theorem pascal_sum (n s : ℕ) :
    (∑ i ∈ Finset.range (n+1+1), summand (n+1) s i) =
      (∑ i ∈ Finset.range (n+1), summand n s i) -
        (∑ i ∈ Finset.range (n+1), summand n (s+1) i) := by
  have step (i : ℕ) :
      summand (n+1) s (i+1) = summand n s (i+1) - summand n (s+1) i := by
    unfold summand
    rw [Nat.choose_succ_succ', Nat.cast_add, pow_succ, show s+1+i = s+(i+1) by omega]
    ring
  have tail : (∑ i ∈ Finset.range (n+1), summand n s (i+1)) + summand n s 0 =
      ∑ i ∈ Finset.range (n+1), summand n s i := by
    rw [← Finset.sum_range_succ', Finset.sum_range_succ]
    simp [summand]
  have first : summand (n+1) s 0 = summand n s 0 := by simp [summand]
  rw [Finset.sum_range_succ',first]
  simp_rw [step]
  rw [Finset.sum_sub_distrib, sub_add_eq_add_sub, tail]

private theorem difference (n s : ℕ) (hs : 0 < s) :
    1 / ((s * Nat.choose (n+s) n : ℕ) : ℝ) -
      1 / (((s+1) * Nat.choose (n+(s+1)) n : ℕ) : ℝ) =
    1 / ((s * Nat.choose (n+1+s) (n+1) : ℕ) : ℝ) := by
  have hp : 0 < Nat.choose (n+s) n := Nat.choose_pos (by omega)
  have hq : 0 < Nat.choose (n+1+s) (n+1) := Nat.choose_pos (by omega)
  have ab : (s+1) * Nat.choose (n+(s+1)) n = (n+s+1) * Nat.choose (n+s) n := by
    rw [← Nat.add_assoc, Nat.mul_comm, Nat.mul_comm (n+s+1), Nat.choose_mul_succ_eq,
      show n+s+1-n = s+1 by omega]
  have ac : (n+s+1) * Nat.choose (n+s) n = (n+1) * Nat.choose (n+1+s) (n+1) := by
    rw [Nat.add_one_mul_choose_eq, Nat.mul_comm, show n+1+s = n+s+1 by omega]
  rw [ab]
  calc
    _ = ((n+1:ℕ):ℝ) / ((s:ℝ) * (((n+s+1) * Nat.choose (n+s) n : ℕ):ℝ)) := by
      push_cast
      field_simp
      ring
    _ = _ := by
      rw [ac]
      push_cast
      field_simp

theorem alternating (n s : ℕ) (hs : 0 < s) :
    (∑ i ∈ Finset.range (n+1), (-1:ℝ)^i * (Nat.choose n i : ℝ) / ((s+i:ℕ):ℝ)) =
      1 / ((s * Nat.choose (n+s) n : ℕ) : ℝ) := by
  change (∑ i ∈ Finset.range (n+1), summand n s i) = _
  induction n generalizing s with
  | zero => simp [summand]
  | succ n ih =>
    rw [pascal_sum, ih s hs, ih (s+1) (by omega)]
    exact difference n s hs

def modulus (n : ℕ) := (n+1) * Nat.choose (n+(n+1)) n

theorem modulus_lower (n : ℕ) : 2^n ≤ modulus n := by
  have central (m : ℕ) : 2^m ≤ Nat.choose (m+(m+1)) m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show m.succ + (m.succ + 1) = (m+(m+1)+1)+1 by omega]
      apply le_trans _ (Nat.choose_le_succ ..)
      rw [Nat.choose_succ_succ', ← Nat.choose_symm_add, pow_succ]
      omega
  exact (central n).trans (Nat.le_mul_of_pos_left _ (by omega))

theorem modulus_upper (n : ℕ) : modulus n ≤ 2^(3*n+1) := by
  calc
    _ ≤ 2^n * 2^(n+(n+1)) := Nat.mul_le_mul Nat.lt_two_pow_self (Nat.choose_le_two_pow _ _)
    _ = _ := by rw [← pow_add, show n+(n+(n+1)) = 3*n+1 by omega]

#print axioms alternating
#print axioms modulus_lower
#print axioms modulus_upper
end Bridge.Workspace
