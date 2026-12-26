import SolverDegree
import Mathlib.Data.Nat.Choose.Bounds

namespace Bridge.Workspace

theorem sum_growth (f : ℕ → ℤ) (n w : ℕ) (h : ∀ j < n, (f j).natAbs < 2^w) :
    (∑ j ∈ Finset.range n, f j).natAbs < 2^(n+w) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have a := ih (fun j hj => h j (by omega))
    have b := (h n (by omega)).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_left w n))
    rw [Finset.sum_range_succ,Nat.succ_add,pow_succ]
    apply lt_of_le_of_lt (Int.natAbs_add_le _ _)
    omega

theorem prod_growth (f : ℕ → ℤ) (n w : ℕ) (h : ∀ j < n, (f j).natAbs < 2^w) :
    (∏ j ∈ Finset.range n, f j).natAbs < 2^(n*w+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ,Int.natAbs_mul,Nat.succ_mul,
      Nat.add_right_comm (n*w) w 1,pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt (ih (fun j hj => h j (by omega))) (h n (by omega))

theorem choose_growth (n j : ℕ) : (Nat.choose n j : ℤ).natAbs < 2^(n+1) := by
  rw [Int.natAbs_natCast]
  exact (Nat.choose_le_two_pow _ _).trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))

theorem power_growth (a : ℤ) (n w : ℕ) (ha : a.natAbs < 2^w) :
    (a^n).natAbs < 2^(n*w+1) := by
  simpa using prod_growth (fun _ => a) n w (fun _ _ => ha)

#print axioms sum_growth
#print axioms prod_growth
#print axioms choose_growth
#print axioms power_growth
end Bridge.Workspace
