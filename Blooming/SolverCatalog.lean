import SolverThomRead
import SolverIndexLocal
import SolverDrawingEquation
import SolverPolyInputs

namespace FiniteDrawing.FiniteZero.Thom
open Bridge.Workspace Complexity Finset
noncomputable section
open scoped Classical

theorem coeff_ne {d : ℕ} {p : Poly} (hp : p ≠ 0) (dp : natDegree p ≤ d) :
    ∃ j ≤ d, p.coeff j ≠ 0 := ⟨_,dp,lc_ne hp⟩

theorem catalog_cover {d : ℕ} {p : Poly} (hp : p ≠ 0) (dp : natDegree p ≤ d)
    {a : ℝ} (ha : p.eval a = 0) :
    ∃ i < SignHash.width d, rootAt d p.coeff i = a := by
  rw [eval_value dp] at ha
  exact ⟨_,root_label_lt d p.coeff a,rootAt_eq (coeff_ne hp dp) ha rfl⟩

theorem value_at_zero (p : Poly) : p.eval 0 = p.coeff 0 := by
  rw [eval_value (le_refl (natDegree p)),value,sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos _))]
  · simp
  · exact fun j _ ne => by rw [zero_pow ne,mul_zero]

theorem label_space_bound {d w : ℕ} (h : d ≤ 2^w) :
    SignHash.width d ≤ 2^(4*w+4) := by
  have a : 1 ≤ 2^w := Nat.two_pow_pos _
  have b : 2^w ≤ (2^w)^4 := by simpa using Nat.pow_le_pow_right a (show 1 ≤ 4 by decide)
  have c : d^4 ≤ (2^w)^4 := Nat.pow_le_pow_left h _
  rw [pow_add,Nat.mul_comm 4,pow_mul]
  unfold SignHash.width SignHash.limit SignHash.bits
  nlinarith

#print axioms catalog_cover
#print axioms label_space_bound
end
end FiniteDrawing.FiniteZero.Thom
