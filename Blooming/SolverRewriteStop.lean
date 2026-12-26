import SolverRewrite
import SolverWalk

namespace Bridge.Workspace.Rewrite
open Finset Radix

theorem last_zero (D : ℕ) (p : ℕ → ℕ) (k : ℕ) :
    last D p k = 0 ↔ ∀ j < k, p j ≤ D := by
  induction k with
  | zero => simp [last]
  | succ k ih =>
    rw [last]
    split
    · rename_i gt
      exact iff_of_false (by omega) (fun h => gt.not_ge (h k (Nat.lt_succ_self _)))
    · rename_i le
      rw [ih]
      constructor
      · intro h j hj
        by_cases e : j = k
        · exact e ▸ (Nat.le_of_not_lt le)
        exact h j (by omega)
      · exact fun h j hj => h j (Nat.lt_succ_of_lt hj)

theorem last_pos (D : ℕ) (p : ℕ → ℕ) (k : ℕ) (h : 0 < last D p k) :
    last D p k - 1 < k ∧ D < p (last D p k - 1) := by
  induction k with
  | zero => simp [last] at h
  | succ k ih =>
    by_cases e : D < p k
    · simp [last,e]
    · rw [last,ite_eq_right e] at h ⊢
      exact ⟨Nat.lt_succ_of_lt (ih h).1,(ih h).2⟩

theorem addr_head (k B a : ℕ) (p : ℕ → ℕ) (hp : ∀ j < k, p j ≤ B) :
    head k B (addr k B a p) = a :=
  div_add_pack _ _ _ (Nat.succ_pos _) (fun j hj => Nat.lt_succ_of_le (hp j hj)) a

theorem addr_digits (k B a : ℕ) (p : ℕ → ℕ) (hp : ∀ j < k, p j ≤ B)
    (j : ℕ) (hj : j < k) : digits B (addr k B a p) j = p j :=
  get_add_pack _ _ _ (Nat.succ_pos _) (fun i hi => Nat.lt_succ_of_le (hp i hi)) a j hj

theorem value_addr (k B a : ℕ) (p : ℕ → ℕ) (hp : ∀ j < k, p j ≤ B)
    (z : ℝ × (ℕ → ℝ)) :
    value k B z (addr k B a p) = z.1⁻¹ ^ a * ∏ j ∈ range k, z.2 j ^ p j := by
  rw [value,addr_head k B a p hp]
  exact congrArg (_ * ·) (prod_congr rfl fun j hj => by rw [addr_digits k B a p hp j (mem_range.mp hj)])

theorem terminal_lt (k D B a : ℕ) (le : D ≤ B) (ha : a < (B+1)*(D+1)^k) :
    terminal k D B a < (B+1)*(B+1)^k := by
  have head_lt : head k D a < B+1 :=
    (Nat.div_lt_iff_lt_mul (pow_pos (Nat.succ_pos D) k)).mpr ha
  have low (j : ℕ) (_ : j < k) : digits D a j < B+1 :=
    (Nat.mod_lt _ (Nat.succ_pos D)).trans_le (Nat.succ_le_succ le)
  exact add_pack_lt _ _ _ (Nat.succ_pos _) low head_lt

theorem terminal_reverse (k D B a : ℕ) (fit : ∀ j < k, digits D a j ≤ B) :
    terminal k B D (terminal k D B a) = a := by
  have high : head k B (terminal k D B a) = head k D a :=
    addr_head _ _ _ _ fit
  have low (j : ℕ) (hj : j < k) : digits B (terminal k D B a) j = digits D a j :=
    addr_digits _ _ _ _ fit j hj
  have packed : pack (D+1) k (digits B (terminal k D B a)) = pack (D+1) k (digits D a) :=
    sum_congr rfl fun j hj => by rw [low j (mem_range.mp hj)]
  rw [terminal,addr,high,packed]
  exact unpack _ _ _

theorem stop (k D B L m : ℕ) (e : Powers) (c : Coefs) (z : ℝ × (ℕ → ℝ))
    (le : D ≤ B) (i : ℕ) (h : allowed k B i) (r : rank k D B i = 0) :
    (∀ j < 2^m, transfer k D B L e c i j = if i = j then 1 else 0) ∧
    value k B z i = ∑ a ∈ range ((B+1)*(D+1)^k),
      (Walk.pow m (transfer k D B L e c) 0 i (terminal k D B a) : ℝ) *
        value k B z (terminal k D B a) := by
  have high : head k B i < B+1 := by unfold allowed at h; omega
  have done : pivot k D B i = 0 := by
    unfold rank at r
    split at r <;> omega
  have fit := (last_zero D (digits B i) k).mp done
  have low (j : ℕ) (hj : j < k) : digits B i j < D+1 := Nat.lt_succ_of_le (fit j hj)
  have pos : terminal k B D i < (B+1)*(D+1)^k :=
    add_pack_lt _ _ _ (Nat.succ_pos _) low high
  refine ⟨fun j _ => by simp [transfer,done],?_⟩
  rw [sum_eq_single_of_mem _ (mem_range.mpr pos)]
  · simp [terminal_reverse k B D i fit,Walk.pow]
  · intro a _ ne
    have diff : i ≠ terminal k D B a := by
      intro eq
      apply ne
      rw [eq,terminal_reverse k D B a]
      exact fun _ _ => (Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos D))).trans le
    simp [Walk.pow,diff]

#print axioms last_zero
#print axioms last_pos
#print axioms value_addr
#print axioms terminal_lt
#print axioms stop
end Bridge.Workspace.Rewrite
