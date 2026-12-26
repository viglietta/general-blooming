import SolverParam

namespace Bridge.Workspace.Param
open Finset Radix Rewrite
noncomputable section
variable {k n B D E N L M m i u : ℕ} {p e : Powers} {c : Coefs} {T x : ℕ → ℝ}

theorem place {a b : ℕ → ℕ} (ha : ∀ j < k, a j ≤ B) (hb : ∀ j < n, b j ≤ N) :
    loc k n B N a b < rows k n B N ∧
    head n N (loc k n B N a b) < (B+1)^k ∧
    (∀ j < k, params n B N (loc k n B N a b) j = a j) ∧
    ∀ j < n, digits N (loc k n B N a b) j = b j := by
  have fit := fun j hj => Nat.lt_succ_of_le (ha j hj)
  have high := pack_lt _ _ _ (Nat.succ_pos _) fit
  have hh := addr_head n N (pack (B+1) k a) b hb
  refine ⟨add_pack_lt _ _ _ (Nat.succ_pos _) (fun j hj => Nat.lt_succ_of_le (hb j hj)) high,
    hh.symm ▸ high,?_,addr_digits n N _ b hb⟩
  intro j hj
  unfold params loc
  rw [hh]
  exact get_pack _ _ a (Nat.succ_pos _) fit j hj

theorem eval_loc {a b : ℕ → ℕ} (ha : ∀ j < k, a j ≤ B) (hb : ∀ j < n, b j ≤ N) :
    val k n B N T x (loc k n B N a b) = Polar.mon k T a * Polar.mon n x b := by
  obtain ⟨_,_,high,low⟩ := place ha hb
  unfold val Polar.mon
  congr 1
  · exact prod_congr rfl fun j hj => by rw [high j (mem_range.mp hj)]
  · exact prod_congr rfl fun j hj => by rw [low j (mem_range.mp hj)]

theorem out_lt (le : D ≤ N) {a : ℕ} (ha : a < rows k n B D) :
    terminal n D N a < rows k n B N := by
  have hi : head n D a < (B+1)^k :=
    (Nat.div_lt_iff_lt_mul (pow_pos (Nat.succ_pos D) n)).mpr ha
  exact add_pack_lt _ _ _ (Nat.succ_pos _)
    (fun _ _ => (Nat.mod_lt _ (Nat.succ_pos D)).trans_le (Nat.succ_le_succ le)) hi

theorem halt (p e : Powers) (c : Coefs) (T x : ℕ → ℝ) (L m : ℕ)
    (le : D ≤ N) (h : room k n B E N u) (r : measure n D N u = 0) :
    (∀ v < 2^m, step k n B D N L p e c u v = if u = v then 1 else 0) ∧
    val k n B N T x u = ∑ a ∈ range (rows k n B D),
      (Walk.pow m (step k n B D N L p e c) 0 u (terminal n D N a) : ℝ) *
        val k n B N T x (terminal n D N a) := by
  have done : pivot n D N u = 0 := by
    unfold measure at r
    split at r <;> omega
  have fit := (last_zero D (digits N u) n).mp done
  have pos : terminal n N D u < rows k n B D :=
    add_pack_lt _ _ _ (Nat.succ_pos _) (fun j hj => Nat.lt_succ_of_le (fit j hj)) h.1
  refine ⟨fun j _ => by simp [step,done],?_⟩
  rw [sum_eq_single_of_mem _ (mem_range.mpr pos)]
  · simp [terminal_reverse n N D u fit,Walk.pow]
  · intro a _ ne
    have diff : u ≠ terminal n D N a := by
      intro eq
      apply ne
      rw [eq,terminal_reverse n D N a]
      exact fun _ _ => (Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos D))).trans le
    simp [Walk.pow,diff]

#print axioms halt

end
end Bridge.Workspace.Param
