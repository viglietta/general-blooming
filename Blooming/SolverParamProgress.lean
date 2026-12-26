import SolverParamLoc

namespace Bridge.Workspace.Param
open Finset Radix Rewrite
noncomputable section
variable {k n B D E N L M m i u : ℕ} {p e : Powers} {c : Coefs} {T x : ℕ → ℝ}

theorem progress (h : room k n B E N u) (r : 0 < measure n D N u)
    (deg : Degree k n D E L p e) (t : ℕ) (ht : t < L) :
    goal k n B D N p e u t < rows k n B N ∧
    room k n B E N (goal k n B D N p e u t) ∧
    measure n D N (goal k n B D N p e u t) < measure n D N u ∧
    ∀ j < k, next n B N p u (pivot n D N u - 1) t j =
      params n B N u j + p (pivot n D N u - 1) t j := by
  let i := pivot n D N u - 1
  have ne : pivot n D N u ≠ 0 := by intro a; simp [measure,a] at r
  have hp : i < n ∧ D < digits N u i :=
    last_pos _ _ _ (Nat.pos_of_ne_zero ne)
  let a := next n B N p u i t
  let b := nextExp D N i (digits N u) (e i t)
  have hw := h.2.1
  have ht' := deg i hp.1 t ht
  have shift : weight n b + 1 ≤ weight n (digits N u) := by
    have low := (next_weight n D N (N-weight n (digits N u)) i (digits N u) (e i t)
      hp.1 hp.2 (by omega) ht'.1).1
    unfold b
    omega
  have hb : ∀ j < n, b j ≤ N := fun j _ => nextExp_le _ _ _ _ _ j
  have ha : ∀ j < k, a j ≤ B := fun _ _ => Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos B))
  have sum (j : ℕ) (hj : j < k) :
      params n B N u j + p i t j + weight n b * E ≤ B := by
    have sm := Nat.mul_le_mul_right E shift
    rw [Nat.add_mul,one_mul] at sm
    have h₁ := ht'.2 j hj
    have h₂ := h.2.2 j hj
    omega
  have add (j : ℕ) (hj : j < k) : a j = params n B N u j + p i t j :=
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le (le_trans (Nat.le_add_right _ _) (sum j hj)))
  obtain ⟨fit,high,pa,sp⟩ := place ha hb
  have wt : weight n (digits N (loc k n B N a b)) = weight n b :=
    sum_congr rfl fun j hj => sp j (mem_range.mp hj)
  refine ⟨fit,⟨high,wt.symm ▸ (Nat.le_trans (Nat.le_of_succ_le shift) hw),?_⟩,?_,add⟩
  · intro j hj
    change params n B N (loc k n B N a b) j + weight n (digits N (loc k n B N a b)) * E ≤ B
    rw [wt,pa j hj,add j hj]
    exact sum j hj
  · change measure n D N (loc k n B N a b) < _
    rw [measure,measure,ite_eq_right ne,wt]
    split <;> omega

#print axioms progress

end
end Bridge.Workspace.Param
