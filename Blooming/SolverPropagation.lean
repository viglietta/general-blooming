import SolverSplitVertex

namespace Bridge.Workspace.Walk
open Finset

theorem propagate_step (m : ℕ) (T : ℕ → ℕ → ℤ) (rows : ℕ) (out : ℕ → ℕ)
    (b : ℕ → ℝ) (hout : ∀ a < rows, out a < 2^m) (n i : ℕ) (hi : i < 2^m) :
    (∑ a ∈ range rows, (pow m T (n+1) i (out a) : ℝ) * b a) =
      ∑ k ∈ range (2^m), (T i k : ℝ) *
        ∑ a ∈ range rows, (pow m T n k (out a) : ℝ) * b a := by
  simp only [mul_sum]
  rw [sum_comm (s := range (2^m))]
  apply sum_congr rfl
  intro a ha
  rw [pow_left _ _ _ _ _ hi (hout a (mem_range.mp ha)),Int.cast_sum,sum_mul]
  simp only [Int.cast_mul,_root_.mul_assoc]

theorem propagate (m : ℕ) (T : ℕ → ℕ → ℤ) (g : ℕ → ℝ) (r : ℕ → ℕ)
    (allowed : ℕ → Prop) (rows : ℕ) (out : ℕ → ℕ) (b : ℕ → ℝ)
    (hout : ∀ a < rows, out a < 2^m)
    (zero : ∀ i < 2^m, allowed i → r i = 0 →
      (∀ k < 2^m, T i k = if i = k then 1 else 0) ∧
      g i = ∑ a ∈ range rows, (pow m T 0 i (out a) : ℝ) * b a)
    (step : ∀ i < 2^m, allowed i → 0 < r i →
      (g i = ∑ k ∈ range (2^m), (T i k : ℝ) * g k) ∧
      ∀ k < 2^m, T i k ≠ 0 → allowed k ∧ r k < r i)
    (n i : ℕ) (hi : i < 2^m) (ha : allowed i) (hr : r i ≤ n) :
    g i = ∑ a ∈ range rows, (pow m T n i (out a) : ℝ) * b a := by
  induction n generalizing i with
  | zero => exact (zero i hi ha (by omega)).2
  | succ n ih =>
    rw [propagate_step m T rows out b hout n i hi]
    rcases Nat.eq_zero_or_pos (r i) with h|h
    · have stop := (zero i hi ha h).1
      rw [sum_eq_single_of_mem i (mem_range.mpr hi)]
      · simpa [stop i hi] using ih i hi ha (by omega)
      · intro k hk hne
        simp [stop k (mem_range.mp hk),Ne.symm hne]
    · obtain ⟨unroll,down⟩ := step i hi ha h
      rw [unroll]
      apply sum_congr rfl
      intro k hk
      by_cases e : T i k = 0
      · simp [e]
      obtain ⟨hv,lt⟩ := down k (mem_range.mp hk) e
      rw [ih k (mem_range.mp hk) hv (by omega)]

#print axioms propagate
end Bridge.Workspace.Walk
