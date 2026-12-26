import SolverIndexDerivative
import SolverThomInteger

namespace Bridge.Workspace.BandLimit
open FiniteDrawing.FiniteZero.Thom Filter Topology Set
noncomputable section

def factor : ℕ → ℝ
  | 0 => 1
  | r+1 => ((r+1 : ℕ) : ℝ) * factor r

theorem factor_pos (r : ℕ) : 0 < factor r := by
  induction r with
  | zero => simp [factor]
  | succ r ih => exact mul_pos (by positivity) ih

variable {p : Poly} {a : ℝ} {r : ℕ}

theorem zero_iterate (r : ℕ) : derivative^[r] (0 : Poly) = 0 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply',ih]
    ext i
    simp [derivative_coeff]

theorem divide_at (lo : ∀ j < r, (derivative^[j] p).eval a = 0) :
    Factor p a r ((derivative^[r] p).eval a / factor r) := by
  induction r generalizing p with
  | zero => simpa [factor] using Factor.simple p a
  | succ r ih =>
    by_cases nz : p = 0
    · rw [nz,zero_iterate,Polynomial.eval_zero,zero_div]
      exact Factor.zero _ _
    have root : p.eval a = 0 := lo 0 (Nat.zero_lt_succ _)
    have big := (germ_root nz a).mpr root
    have unit := (germ p a).regular nz
    have top := derivative_order nz root
    have q : Factor (derivative p) a r ((derivative^[r+1] p).eval a / factor r) := by
      rw [Function.iterate_succ_apply]
      apply ih
      intro j hj
      rw [← Function.iterate_succ_apply]
      exact lo _ (Nat.succ_lt_succ hj)
    have bound := q.bound top (mul_ne_zero (Nat.cast_pos.mpr big).ne' unit)
    rcases bound.eq_or_lt with e|lt
    · have exactOrd : (germ p a).ord = r+1 := by omega
      have t := q.eq (show Factor (derivative p) a r
        (((germ p a).ord : ℝ) * (germ p a).unit) from e.symm ▸ top)
      have t' := (div_eq_iff (factor_pos r).ne').mp t
      rw [exactOrd] at t'
      have goal : (derivative^[r+1] p).eval a / factor (r+1) = (germ p a).unit := by
        rw [div_eq_iff (factor_pos _).ne',t',factor]
        ring
      rw [goal]
      exact exactOrd ▸ (germ p a).factor
    · have t := q.eq (top.lower lt)
      have z := (div_eq_zero_iff.mp t).resolve_right (factor_pos r).ne'
      rw [z,zero_div]
      exact (germ p a).factor.lower (by omega)

theorem top_jet (nz : p ≠ 0) (a : ℝ) : (derivative^[natDegree p] p).eval a ≠ 0 := by
  rw [eval_jet le_rfl,jet,Nat.sub_self,value,Finset.sum_range_one,pow_zero,mul_one,iterate_diff,
    Nat.zero_add]
  exact mul_ne_zero (lc_ne nz) (Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity)

#print axioms divide_at
#print axioms top_jet

end
end Bridge.Workspace.BandLimit
