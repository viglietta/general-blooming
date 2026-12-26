import SolverRewrite

namespace Bridge.Workspace.Rewrite
open Radix Finset

theorem seed_spec (k B M N i : ℕ) (z : ℝ × (ℕ → ℝ)) (hi : i < k) (hb : M+N ≤ B)
    (a : Fin (M+1)) (b : Fin (N+1)) :
    let u := seed k B N i (a.val*(N+1)+b.val)
    u < (B+1)*(B+1)^k ∧ allowed k B u ∧
      value k B z u = (z.1⁻¹)^a.val * (z.2 i)^b.val := by
  have low : (a.val*(N+1)+b.val) % (N+1) = b.val := by
    rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt b.isLt]
  have high : (a.val*(N+1)+b.val) / (N+1) = a.val := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ (Nat.succ_pos _),Nat.div_eq_of_lt b.isLt,zero_add]
  let p := unit i b.val
  have bound (j : ℕ) (_ : j < k) : p j < B+1 := by
    simp only [p,unit]
    split <;> omega
  let u := addr k B a.val p
  have big : head k B u = a.val := div_add_pack _ _ p (Nat.succ_pos _) bound _
  have dig (j : ℕ) (hj : j ∈ range k) : digits B u j = p j :=
    get_add_pack _ _ p (Nat.succ_pos _) bound _ _ (mem_range.mp hj)
  simp only [seed,low,high]
  refine ⟨add_pack_lt _ _ p (Nat.succ_pos _) bound (by omega),?_,?_⟩
  · change head k B u + (∑ j ∈ range k, digits B u j) ≤ B
    rw [big,sum_congr rfl dig]
    have w : (∑ j ∈ range k, p j) = b.val := by simp [p,unit,hi]
    rw [w]
    omega
  · change z.1⁻¹ ^ head k B u * (∏ j ∈ range k, z.2 j ^ digits B u j) = _
    rw [big,prod_eq_single_of_mem i (mem_range.mpr hi)]
    · rw [dig i (mem_range.mpr hi)]
      simp [p,unit]
    · intro j hj ne
      rw [dig j hj]
      simp [p,unit,ne]

theorem rank_bound (k D B u : ℕ) : rank k D B u ≤ B+1 := by
  unfold rank
  split <;> omega

#print axioms seed_spec
end Bridge.Workspace.Rewrite
