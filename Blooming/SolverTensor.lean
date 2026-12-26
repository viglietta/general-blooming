import SolverRadix

namespace Bridge.Workspace.Grid
open Finset Radix

theorem sum_blocks {R : Type*} [AddCommMonoid R] (n l : ℕ) (g : ℕ → R) :
    (∑ v ∈ range (n*l), g v) =
      ∑ t ∈ range n, ∑ w ∈ range l, g (t*l+w) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

theorem prod_block {R : Type*} [CommMonoid R] (b k t w : ℕ) (ht : t < b)
    (hw : w < b^k) (f : ℕ → ℕ → R) :
    (∏ j ∈ range (k+1), f j (get b (t*b^k+w) j)) =
      (∏ j ∈ range k, f j (get b w j)) * f k t := by
  have hb : 0 < b := Nat.zero_lt_of_lt ht
  have bound : ∀ j < k, get b w j < b := fun _ _ => Nat.mod_lt _ hb
  have high : get b (t*b^k+w) k = t := by
    rw [Radix.get,← pack_get b k w hb hw,div_add_pack b k _ hb bound,Nat.mod_eq_of_lt ht]
  rw [prod_range_succ,high]
  apply congrArg (· * f k t)
  apply prod_congr rfl
  intro j hj
  have low := get_add_pack b k _ hb bound t j (mem_range.mp hj)
  rw [pack_get b k w hb hw] at low
  rw [low]

theorem sum_grid_ring {R : Type*} [CommSemiring R] (b k : ℕ) (f : ℕ → ℕ → R) :
    (∑ v ∈ range (b^k), ∏ j ∈ range k, f j (get b v j)) =
      ∏ j ∈ range k, ∑ u ∈ range b, f j u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',sum_blocks,prod_range_succ,← ih,mul_sum]
    apply sum_congr rfl
    intro t ht
    rw [sum_mul]
    exact sum_congr rfl fun w hw => prod_block b k t w (mem_range.mp ht) (mem_range.mp hw) f

theorem sum_grid (b k : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ v ∈ range (b^k), ∏ j ∈ range k, f j (get b v j)) =
      ∏ j ∈ range k, ∑ u ∈ range b, f j u :=
  sum_grid_ring b k f

#print axioms sum_grid
end Bridge.Workspace.Grid
