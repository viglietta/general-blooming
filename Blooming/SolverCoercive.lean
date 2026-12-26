import SolverBoxed
import SolverCritical
import Mathlib.Topology.Order.Compact

namespace FiniteDrawing.FiniteZero
variable {ι : Type} [Fintype ι] (d : ℕ)

noncomputable def penalty (z : ι → ℝ) := ∑ i, z i ^ (2*d+2)

private theorem even_nonneg (x : ℝ) : 0 ≤ x ^ (2*d+2) := by
  rw [show 2*d+2 = (d+1)*2 by omega,pow_mul]
  exact sq_nonneg _

theorem penalty_nonneg (z : ι → ℝ) : 0 ≤ penalty d z :=
  Finset.sum_nonneg fun _ _ => even_nonneg d _

theorem penalty_cont : Continuous (penalty (ι:=ι) d) :=
  continuous_finsetSum _ (fun i _ => (continuous_apply i).pow _)

theorem penalty_coord (z : ι → ℝ) (i : ι) : |z i| ≤ max 1 (penalty d z) := by
  rcases le_total |z i| 1 with h|h
  · exact h.trans (le_max_left ..)
  apply le_trans _ (le_max_right ..)
  have a := le_self_pow₀ h (show 2*d+2 ≠ 0 by omega)
  rw [← abs_pow,abs_of_nonneg (even_nonneg d _)] at a
  exact a.trans (Finset.single_le_sum (f:=fun j => z j ^ (2*d+2))
    (fun j _ => even_nonneg d _) (Finset.mem_univ i))

theorem penalty_compact (B : ℝ) : IsCompact {z : ι → ℝ | penalty d z ≤ B} := by
  have h : 0 ≤ max 1 B := zero_le_one.trans (le_max_left ..)
  apply (isCompact_closedBall (0 : ι → ℝ) (max 1 B)).of_isClosed_subset
    (isClosed_le (penalty_cont d) continuous_const)
  intro z hz
  rw [Metric.mem_closedBall,dist_pi_le_iff h]
  intro i
  rw [Real.dist_eq,Pi.zero_apply,sub_zero]
  exact (penalty_coord d z i).trans (max_le_max le_rfl hz)

theorem penalty_min {C : Set (ι → ℝ)} (closed : IsClosed C) (ne : C.Nonempty) :
    ∃ x ∈ C, ∀ y ∈ C, penalty d x ≤ penalty d y := by
  obtain ⟨z,hz⟩ := ne
  have h := (penalty_compact d (penalty d z)).inter_right closed
  obtain ⟨x,⟨hx,cx⟩,least⟩ := h.exists_isMinOn
    ⟨z,show penalty d z ≤ penalty d z from le_rfl,hz⟩ (penalty_cont d).continuousOn
  refine ⟨x,cx,fun y hy => ?_⟩
  rcases le_total (penalty d y) (penalty d z) with l|r
  · exact least ⟨l,hy⟩
  · exact le_trans (show penalty d x ≤ penalty d z from hx) r

#print axioms penalty_nonneg
#print axioms penalty_cont
#print axioms penalty_compact
#print axioms penalty_min
end FiniteDrawing.FiniteZero
