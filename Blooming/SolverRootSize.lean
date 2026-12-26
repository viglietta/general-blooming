import SolverDegree
import Mathlib.Data.Fin.Rev

namespace FiniteDrawing.FiniteZero
open Finset

variable {N H : ℕ} (g : Fin (N+1) → ℤ) (ne : ∃ i, g i ≠ 0)
    (cost : ∀ i, (g i).natAbs ≤ H) {x : ℝ}
    (eq : (∑ b, (g b : ℝ) * x^b.val) = 0)
include ne cost eq

theorem root_height : |x| ≤ (H : ℝ) + 1 := by
  by_contra! large
  let nz := univ.filter (fun b => g b ≠ 0)
  have mem (b) : b ∈ nz ↔ g b ≠ 0 := by simp [nz]
  obtain ⟨k,hk⟩ := ne
  obtain ⟨a,ha,top⟩ := exists_max_image nz Fin.val ⟨k,(mem k).mpr hk⟩
  let p (b : Fin (N+1)) := (g b : ℝ) * x^b.val
  let u (j : ℕ) := |x| ^ (min j a.val)
  have lead : |x|^a.val ≤ |p a| := by
    have lower : 1 ≤ |(g a : ℝ)| := by
      rw [← Int.cast_abs,← Int.natCast_natAbs]
      exact_mod_cast (show 1 ≤ (g a).natAbs from Int.natAbs_pos.mpr ((mem a).mp ha))
    unfold p
    rw [abs_mul,abs_pow]
    exact le_mul_of_one_le_left (by positivity) lower
  have small (b : Fin (N+1)) (hb : b ∈ univ.erase a) :
      |p b| ≤ u (b.val+1) - u b.val := by
    have diff := (mem_erase.mp hb).1
    by_cases lt : b.val < a.val
    · have upper : |(g b : ℝ)| ≤ (H : ℝ) := by
        rw [← Int.cast_abs,← Int.natCast_natAbs]
        exact_mod_cast cost b
      unfold p u
      rw [abs_mul,abs_pow,min_eq_left (Nat.succ_le_of_lt lt),min_eq_left lt.le,pow_succ,
        ← mul_sub_one,mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have gt : a.val < b.val := by omega
    have gb : g b = 0 := by
      by_contra no
      exact gt.not_ge (top b ((mem b).mpr no))
    simp [p,u,gb,min_eq_right gt.le,min_eq_right (show a.val ≤ b.val+1 by omega)]
  have tail : ∑ b ∈ univ.erase a, p b = -p a := by
    apply eq_neg_iff_add_eq_zero.mpr
    rw [sum_erase_add _ _ (mem_univ a)]
    exact eq
  have telescopes : ∑ b ∈ univ.erase a, (u (b.val+1) - u b.val) = |x|^a.val - 1 := by
    have flat : u (a.val+1) - u a.val = 0 := by simp [u]
    rw [← add_zero (∑ b ∈ univ.erase a, (u (b.val+1) - u b.val)),← flat]
    rw [sum_erase_add _ (fun b => u (b.val+1) - u b.val) (mem_univ a),
      Fin.sum_univ_eq_sum_range (fun j => u (j+1) - u j),sum_range_sub]
    simp [u]
  have h := (abs_sum_le_sum_abs p (univ.erase a)).trans (sum_le_sum small)
  rw [tail,abs_neg,telescopes] at h
  linarith

theorem inv_root_height (hx : x ≠ 0) : |x⁻¹| ≤ (H : ℝ) + 1 := by
  apply root_height (fun i => g i.rev) _ (fun i => cost i.rev)
  · rw [← Equiv.sum_comp Fin.revPerm]
    simp only [Fin.revPerm_apply,Fin.rev_rev]
    apply mul_left_cancel₀ (pow_ne_zero N hx)
    rw [mul_zero,Finset.mul_sum]
    refine (Finset.sum_congr rfl ?_).trans eq
    intro b _
    have add : b.rev.val + b.val = N := by simp [Fin.rev]; omega
    rw [mul_left_comm,show x^N = x^b.rev.val * x^b.val by rw [← pow_add,add],
      inv_pow,mul_comm (x^b.rev.val),mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hx),mul_one]
  · obtain ⟨b,hb⟩ := ne
    exact ⟨b.rev,by simpa using hb⟩

theorem root_size : |x| ≤ ((N+1 : ℕ) : ℝ) * (H : ℝ) + 1 := by
  apply (root_height g ne cost eq).trans
  exact add_le_add_left (le_mul_of_one_le_left (by positivity) (by simp)) _

theorem inv_root_size (hx : x ≠ 0) : |x⁻¹| ≤ ((N+1 : ℕ) : ℝ) * (H : ℝ) + 1 := by
  apply (inv_root_height g ne cost eq hx).trans
  exact add_le_add_left (le_mul_of_one_le_left (by positivity) (by simp)) _

#print axioms root_size
#print axioms inv_root_size
end FiniteDrawing.FiniteZero
