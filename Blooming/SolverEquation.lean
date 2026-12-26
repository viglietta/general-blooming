import CannyProblem

namespace FiniteDrawing.Signs
open LeanCanny.ETR

def residual (p u : Term) : Term :=
  let gap : Term := .add (.mul p u) (.const (-1))
  .mul (.mul gap gap) (.add (.mul p p) (.mul u u))

def equation (n : ℕ) : List Term → Term
  | [] => .const 0
  | p::l => .add (residual p (.var n)) (equation (n+1) l)

theorem residual_nonneg (p u : Term) (z : ℕ → ℝ) : 0 ≤ (residual p u).eval z := by
  simp only [residual,Term.eval]
  exact mul_nonneg (mul_self_nonneg _) (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))

theorem residual_ok (p u : Term) (z : ℕ → ℝ) :
    (residual p u).eval z = 0 ↔ u.eval z = (p.eval z)⁻¹ := by
  by_cases h : p.eval z = 0
  · simp [residual,Term.eval,h,mul_eq_zero]
  have e : 0 < p.eval z * p.eval z + u.eval z * u.eval z :=
    add_pos_of_pos_of_nonneg (mul_self_pos.mpr h) (mul_self_nonneg _)
  simp only [residual,Term.eval,Int.cast_neg,Int.cast_one,mul_eq_zero,e.ne',
    or_false,or_self,← sub_eq_add_neg,sub_eq_zero]
  rw [mul_comm,mul_eq_one_iff_eq_inv₀ h]

theorem equation_nonneg (n : ℕ) (l : List Term) (z : ℕ → ℝ) :
    0 ≤ (equation n l).eval z := by
  induction l generalizing n with
  | nil => simp [equation,Term.eval]
  | cons p l ih => exact add_nonneg (residual_nonneg p (.var n) z) (ih (n+1))

private theorem sum_zero {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a + b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    exact ⟨le_antisymm ((le_add_of_nonneg_right hb).trans_eq h) ha,
      le_antisymm ((le_add_of_nonneg_left ha).trans_eq h) hb⟩
  · rintro ⟨rfl,rfl⟩
    exact add_zero _

theorem equation_ok (n : ℕ) (l : List Term) (z : ℕ → ℝ) :
    (equation n l).eval z = 0 ↔ ∀ i : Fin l.length, z (n+i.val) = ((l.get i).eval z)⁻¹ := by
  induction l generalizing n with
  | nil => simp [equation,Term.eval]
  | cons p l ih =>
    rw [equation,Term.eval,sum_zero (residual_nonneg _ _ _) (equation_nonneg _ _ _),
      residual_ok,Term.eval,ih]
    constructor
    · rintro ⟨a,b⟩ i
      cases i using Fin.cases with
      | zero => exact a
      | succ j =>
        change z (n+(j.val+1)) = ((l.get j).eval z)⁻¹
        rw [show n+(j.val+1) = n+1+j.val by omega]
        exact b j
    · intro h
      refine ⟨h 0,fun i => ?_⟩
      rw [show n+1+i.val = n+(i.val+1) by omega]
      exact h i.succ

theorem equation_arity (n : ℕ) (l : List Term) (h : ∀ p ∈ l, p.arity ≤ n) :
    (equation n l).arity ≤ n + l.length := by
  induction l generalizing n with
  | nil => simp [equation,Term.arity]
  | cons p l ih =>
    have a := h p (List.mem_cons_self ..)
    have b := ih (n+1) (fun q hq => Nat.le_succ_of_le (h q (List.mem_cons_of_mem _ hq)))
    simp only [equation,residual,Term.arity,List.length_cons]
    omega

#print axioms equation_ok
#print axioms equation_arity
end FiniteDrawing.Signs
