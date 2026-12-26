import SolverIndexLine
import Mathlib.Topology.Algebra.Order.Field

namespace FiniteDrawing.FiniteZero.Thom
open Polynomial Filter Topology
noncomputable section

private def reverseValue (p : Poly) (x : ℝ) :=
  ∑ i ∈ Finset.range (natDegree p + 1), p.coeff i * x ^ (natDegree p - i)

private theorem reverse_cont (p : Poly) : Continuous (reverseValue p) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_id.pow _)

private theorem reverse_zero (p : Poly) : reverseValue p 0 = lc p := by
  unfold reverseValue
  rw [Finset.sum_range_succ,Nat.sub_self,pow_zero,mul_one,Finset.sum_eq_zero,zero_add]
  · rfl
  intro i h
  rw [zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp h)),mul_zero]

private theorem reverse_eval (p : Poly) {x : ℝ} (hx : x ≠ 0) :
    p.eval x = reverseValue p x⁻¹ * x ^ natDegree p := by
  rw [eval_value (le_refl (natDegree p)),value,reverseValue,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have le := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have h : x^natDegree p = x^(natDegree p-i) * x^i := by
    rw [← pow_add,Nat.sub_add_cancel le]
  rw [h,mul_assoc,inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ hx)]

theorem infinity_signs {p : Poly} (hp : p ≠ 0) :
    ∀ᶠ t in atTop, signed (p.eval t) = signed (lc p) ∧
      signed (p.eval (-t)) = (-1 : ℤ)^natDegree p * signed (lc p) := by
  have ne : reverseValue p 0 ≠ 0 := by rw [reverse_zero]; exact lc_ne hp
  have near := signed_near (reverse_cont p) ne
  have pos : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have neg : Tendsto (fun t : ℝ => (-t)⁻¹) atTop (𝓝 0) := by simpa using pos.neg
  filter_upwards [eventually_gt_atTop (0 : ℝ),pos.eventually near,neg.eventually near]
    with t ht a b
  constructor
  · rw [reverse_eval p ht.ne',signed_mul,signed_pow,signed_pos ht,one_pow,mul_one]
    exact a.trans (congrArg signed (reverse_zero p))
  · rw [reverse_eval p (neg_ne_zero.mpr ht.ne'),signed_mul,signed_pow,signed_neg,
      signed_pos ht,mul_comm]
    rw [b,reverse_zero]

theorem total_turn {p : Poly} (hp : p ≠ 0) {J : ℝ → ℤ}
    (local_eq : ∀ x ∈ rootSet p, ∃ n u, Factor p x n u ∧ u ≠ 0 ∧ J x = turn n u) :
    (∑ x ∈ rootSet p, J x) = turn (natDegree p) (lc p) := by
  have cover : ∀ᶠ t in atTop, ∀ x ∈ rootSet p, x ∈ Set.Ioo (-t) t := by
    rw [eventually_all_finset]
    intro x _
    filter_upwards [eventually_gt_atTop x,eventually_gt_atTop (-x)] with t r l
    exact ⟨neg_lt.mp l,r⟩
  obtain ⟨t,ht,inside,right,left⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and (cover.and (infinity_signs hp))).exists
  have steps := telescope (rootSet p) ((neg_neg_of_pos ht).trans ht) inside
    (fun x _ hx => (mem_rootSet hp x).mpr hx) local_eq
  rw [right,left,turn_double] at steps
  omega

end
#print axioms total_turn
end FiniteDrawing.FiniteZero.Thom
