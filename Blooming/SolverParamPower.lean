import SolverParamAdvance
namespace Bridge.Workspace.Param
open Finset Radix Rewrite
noncomputable section
variable {k n B D E N L M m i u : ℕ} {p e : Powers} {c : Coefs} {T x : ℕ → ℝ}

theorem seed (hi : i < n) (fit : M + N * E ≤ B) (k j : ℕ) (T x : ℕ → ℝ) :
    start k n B M N i j < rows k n B N ∧ room k n B E N (start k n B M N i j) ∧
    val k n B N T x (start k n B M N i j) =
      Polar.mon k T (digits M (j / (N+1))) * x i ^ (j % (N+1)) := by
  let a := digits M (j / (N+1))
  let b := unit i (j % (N+1))
  have lt : j % (N+1) ≤ N := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos N))
  have ha : ∀ l < k, a l ≤ B :=
    fun _ _ => (Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos M))).trans (by omega)
  have hb : ∀ l < n, b l ≤ N := by
    intro l _
    simp only [b,unit]
    split <;> omega
  obtain ⟨lt',high,pa,sp⟩ := place ha hb
  have wt : weight n (digits N (loc k n B N a b)) ≤ N := by
    have eq : weight n (digits N (loc k n B N a b)) = weight n b :=
      sum_congr rfl fun l hl => sp l (mem_range.mp hl)
    rw [eq]
    simpa [weight,b,unit,hi] using lt
  refine ⟨lt',⟨high,wt,?_⟩,?_⟩
  · intro l hl
    change params n B N (loc k n B N a b) l + _ ≤ B
    rw [pa l hl]
    exact (Nat.add_le_add (Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos M)))
      (Nat.mul_le_mul_right E wt)).trans fit
  · change val k n B N T x (loc k n B N a b) = _
    rw [eval_loc ha hb]
    simp [Polar.mon,b,unit,hi,a]

theorem column (hi : i < n) (le : D ≤ N) (fit : M + N * E ≤ B)
    (size : rows k n B N ≤ 2^m) (deg : Degree k n D E L p e)
    (sol : Solves k n D L p e c T x) (j : ℕ) :
    Polar.mon k T (digits M (j / (N+1))) * x i ^ (j % (N+1)) =
    ∑ a ∈ range (rows k n B D), (matrix k n B D M N L m i p e c a j : ℝ) *
      val k n B N T x (terminal n D N a) := by
  obtain ⟨lt,h,eq⟩ := seed hi fit k j T x
  have ht := lt.trans_le size
  have out : ∀ a < rows k n B D, terminal n D N a < 2^m :=
    fun _ ha => (out_lt le ha).trans_le size
  have r : measure n D N (start k n B M N i j) ≤ N+1 := by
    unfold measure
    split
    · omega
    exact Nat.succ_le_succ h.2.1
  rw [← eq,Walk.propagate m (step k n B D N L p e c) (val k n B N T x) (measure n D N)
    (room k n B E N) (rows k n B D) (terminal n D N)
    (fun a => val k n B N T x (terminal n D N a)) out
    (fun _ _ a b => halt p e c T x L m le a b)
    (fun _ _ a b => advance size a b deg sol) _ _ ht h r]
  refine sum_congr rfl fun a ha => ?_
  rw [matrix,Nat.mod_eq_of_lt ht,Nat.mod_eq_of_lt (out a (mem_range.mp ha))]

#print axioms column

end
end Bridge.Workspace.Param
