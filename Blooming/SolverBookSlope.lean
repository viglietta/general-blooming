import SolverWingChord

noncomputable section
namespace TriangleTree.Balance.Chain
open Finset
set_option maxHeartbeats 300000
variable {n i j : ℕ} (C : Chain n)

theorem speed_le (hi : i ≤ n) : C.speed i ≤ 1 := by
  have a : C.speed 0 = 1 := by simp [speed]
  rcases (Nat.zero_le i).eq_or_lt with e|e
  · rw [← e,a]
  exact (C.decreasing e hi).le.trans a.le

theorem slope_bounds (hi : i < n) :
    0 ≤ C.slope i ∧ C.slope i ≤ C.line i - C.line 0 := by
  induction i with
  | zero => rw [C.ends.2.2,sub_self]; exact ⟨le_rfl,le_rfl⟩
  | succ i ih =>
    obtain ⟨p,q⟩ := ih (Nat.lt_of_succ_lt hi)
    refine ⟨p.trans (C.steeper hi).le,?_⟩
    have a := sub_nonneg.mpr (C.ordered i (i+1) (Nat.lt_succ_self _) hi).le
    have u := mul_le_of_le_one_right a (C.speed_le hi.le)
    linarith only [q,u,C.step i]

theorem intercept_bounds (a : i < j) (b : j ≤ n) :
    C.line i ≤ C.intercept i j ∧ C.intercept i j ≤ C.line (j-1) := by
  have p : 0 < ∑ t ∈ Ico i j, C.w t :=
    sum_pos (fun t u => C.positive t ((mem_Ico.mp u).2.trans_le b))
      ⟨i,mem_Ico.mpr ⟨le_rfl,a⟩⟩
  rw [C.intercept_mean a.le,le_div_iff₀ p,div_le_iff₀ p,mul_sum,mul_sum]
  constructor
  · refine sum_le_sum fun t u => ?_
    obtain ⟨l,h⟩ := mem_Ico.mp u
    rw [mul_comm (C.line i)]
    exact mul_le_mul_of_nonneg_left
      (l.eq_or_lt.elim (fun e => e ▸ le_rfl) (fun e => (C.ordered _ _ e (h.trans_le b)).le))
      (C.positive t (h.trans_le b)).le
  refine sum_le_sum fun t u => ?_
  have h := (mem_Ico.mp u).2
  rw [mul_comm (C.line (j-1))]
  have g : t ≤ j-1 := by omega
  exact mul_le_mul_of_nonneg_left
    (g.eq_or_lt.elim (fun e => e ▸ le_rfl) (fun e => (C.ordered _ _ e (by omega)).le))
    (C.positive t (h.trans_le b)).le

theorem chord_bounds (a : i < j) (b : j ≤ n) :
    0 ≤ C.chordSlope i j ∧ C.chordSlope i j ≤ C.line (j-1) - C.line 0 := by
  obtain ⟨l,u⟩ := C.intercept_bounds a b
  obtain ⟨p,q⟩ := C.slope_bounds (a.trans_le b)
  have t := sub_nonneg.mpr l
  have k := a.le.trans b
  have e : C.chordSlope i j = C.slope i + (C.intercept i j - C.line i)*C.speed i := by
    rw [chordSlope,slope]
    ring
  rw [e]
  exact ⟨add_nonneg p (mul_nonneg t (C.pos k).le),
    by linarith only [q,u,mul_le_of_le_one_right t (C.speed_le k)]⟩

#print axioms chord_bounds
end TriangleTree.Balance.Chain
