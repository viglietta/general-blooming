import SolverParamSplit
import SolverExtremumPolynomial

namespace Bridge.Workspace.Param
open LeanCanny.ETR Filter Topology

variable {k M N a b : ℕ} {c : Polar.Table}

theorem Leading.not_local_zero (h : Leading k M N c a b) (p : Fin k → ℝ) :
    ¬ ∀ᶠ q in 𝓝 p, coeff M c q a b = 0 := by
  intro zero
  let res (T : ℕ → ℝ) (i : Fin k) := T i.val
  have cont : Continuous res := continuous_pi fun _ => continuous_apply _
  have near := cont.tendsto (Formula.extend p)
  rw [show res (Formula.extend p) = p from funext fun i => by
    simp [res,Formula.extend,i.isLt]] at near
  let v (u : ℕ) : ℝ := (c (a*(M+1)^k + u) b : ℝ)
  have van : ∀ᶠ T in 𝓝 (Formula.extend p), Extremum.expand k M v T = 0 := by
    filter_upwards [near.eventually zero] with T e
    refine Eq.trans ?_ e
    refine Finset.sum_congr rfl fun u _ => ?_
    apply congrArg (v u * ·)
    refine Finset.prod_congr rfl fun i hi => ?_
    simp [Formula.extend,Finset.mem_range.mp hi,res]
  obtain ⟨u,hu,ne⟩ := h.nz
  exact ne (Int.cast_eq_zero.mp (Extremum.open_zero k M v (Formula.extend p) van u hu))

theorem Leading.nonzero (h : Leading k M N c a b) :
    ∃ p : Fin k → ℝ, coeff M c p a b ≠ 0 := by
  by_contra! zero
  exact h.not_local_zero 0 (Eventually.of_forall zero)

#print axioms Leading.not_local_zero
#print axioms Leading.nonzero
end Bridge.Workspace.Param
