import SolverScaleMergeSpace
import SolverScaleFamilyLaw
import SolverScaledTestSpace

namespace Bridge.Workspace.Scale
open Complexity FiniteDrawing.FiniteZero.Thom Param Finset
open Emit (ones)
noncomputable section

theorem odd_surj (m : ℕ) (a : ℝ) : ∃ y : ℝ, y^(2*m+1) = a := by
  let r := |a|+1
  have h : 1 ≤ r := by unfold r; linarith [abs_nonneg a]
  have le : |a| ≤ r^(2*m+1) := by
    have u := pow_le_pow_right₀ h (show 1 ≤ 2*m+1 by omega)
    rw [pow_one] at u
    exact le_trans (by unfold r; linarith) u
  have lo : -r ≤ r := by linarith
  have c : Continuous (fun x : ℝ => x^(2*m+1)) := continuous_id.pow _
  have mem : a ∈ Set.Icc ((-r)^(2*m+1)) (r^(2*m+1)) := by
    rw [Odd.neg_pow (show Odd (2*m+1) from ⟨m,by omega⟩)]
    exact abs_le.mp le
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc lo c.continuousOn mem
  exact ⟨x,hx⟩

theorem univariate (M N : ℕ) (c : Polar.Table) (t v : ℝ) :
    Polar.H 1 M N c 0 (fun _ => t) v = Bivariate M N (fun b u => c u b) t v := by
  change (∑ b ∈ range (N+1), Polar.row 1 M c (fun _ => t) b * v ^ b) = _
  unfold Bivariate Extremum.twoValue value
  refine sum_congr rfl fun b _ => congrArg (· * v ^ b) ?_
  rw [Polar.row,pow_one]
  refine sum_congr rfl fun u hu => ?_
  have h := mem_range.mp hu
  simp [Rewrite.digits,Radix.get,Nat.mod_eq_of_lt h]

#print axioms odd_surj
#print axioms univariate
end
end Bridge.Workspace.Scale
