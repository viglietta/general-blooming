import SolverThomSigns
import Mathlib.Algebra.Polynomial.Eval.Defs

namespace FiniteDrawing.FiniteZero.Thom
open Finset
noncomputable section

def natDegree (p : Polynomial ℝ) : ℕ := p.support.sup id

theorem degree_iff {d : ℕ} {p : Polynomial ℝ} :
    natDegree p ≤ d ↔ p.support ⊆ range (d+1) := by
  rw [natDegree,Finset.sup_le_iff]
  exact ⟨fun h i hi => mem_range.mpr (Nat.lt_succ_of_le (h i hi)),
    fun h i hi => Nat.le_of_lt_succ (mem_range.mp (h hi))⟩

def derivative (p : Polynomial ℝ) : Polynomial ℝ :=
  AddMonoidAlgebra.ofCoeff (Finsupp.onFinset (p.support.image Nat.pred) (diff p.coeff) (by
    intro i hi
    have ne : p.coeff (i+1) ≠ 0 := left_ne_zero_of_mul hi
    exact mem_image.mpr ⟨i+1,Polynomial.mem_support_iff.mpr ne,rfl⟩))

theorem derivative_coeff (p : Polynomial ℝ) (i : ℕ) :
    (derivative p).coeff i = p.coeff (i+1) * ((i+1 : ℕ) : ℝ) := rfl

theorem derivative_bound {d : ℕ} {p : Polynomial ℝ} (h : natDegree p ≤ d) :
    natDegree (derivative p) ≤ d-1 := by
  apply degree_iff.mpr
  intro i hi
  have a := Polynomial.mem_support_iff.mp hi
  rw [derivative_coeff] at a
  have b := mem_range.mp ((degree_iff.mp h) (Polynomial.mem_support_iff.mpr
    (left_ne_zero_of_mul a)))
  exact mem_range.mpr (by omega)

theorem eval_value {d : ℕ} {p : Polynomial ℝ} (h : natDegree p ≤ d) (x : ℝ) :
    p.eval x = value d p.coeff x := by
  rw [Polynomial.eval_eq_sum]
  exact Polynomial.sum_eq_of_subset _ (fun _ => zero_mul _) (degree_iff.mp h)

theorem eval_jet {d : ℕ} {p : Polynomial ℝ} (h : natDegree p ≤ d) (j : ℕ) (x : ℝ) :
    (derivative^[j] p).eval x = jet d p.coeff j x := by
  induction j generalizing d p with
  | zero => exact eval_value h x
  | succ j ih =>
    rw [Function.iterate_succ_apply,ih (derivative_bound h),jet,jet,
      Function.iterate_succ_apply (f:=diff),Nat.sub_sub,Nat.add_comm 1 j]
    rfl

theorem polynomial_separate {d : ℕ} {p : Polynomial ℝ} {a b : ℝ}
    (nz : p ≠ 0) (h : natDegree p ≤ d)
    (ha : p.eval a = 0) (hb : p.eval b = 0) (ne : a ≠ b) :
    ∃ j, 1 ≤ j ∧ j ≤ d ∧
      sign ((derivative^[j] p).eval a) ≠ sign ((derivative^[j] p).eval b) := by
  obtain ⟨i,hi⟩ := Polynomial.support_nonempty.mpr nz
  have coeff : ∃ i ≤ d, p.coeff i ≠ 0 :=
    ⟨i,Nat.le_of_lt_succ (mem_range.mp (degree_iff.mp h hi)),Polynomial.mem_support_iff.mp hi⟩
  rw [eval_value h] at ha hb
  obtain ⟨j,pos,le,sep⟩ := separate coeff ha hb ne
  exact ⟨j,pos,le,by rwa [eval_jet h,eval_jet h]⟩

theorem unique {d : ℕ} {p : Polynomial ℝ} {a b : ℝ}
    (nz : p ≠ 0) (h : natDegree p ≤ d) (ha : p.eval a = 0) (hb : p.eval b = 0)
    (same : ∀ j, 1 ≤ j → j ≤ d →
      sign ((derivative^[j] p).eval a) = sign ((derivative^[j] p).eval b)) : a = b := by
  by_contra ne
  obtain ⟨j,hj,le,sep⟩ := polynomial_separate nz h ha hb ne
  exact sep (same j hj le)

end
#print axioms polynomial_separate
#print axioms unique
end FiniteDrawing.FiniteZero.Thom
