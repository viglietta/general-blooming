import SolverParamProjection
import SolverSamples

namespace Bridge.Workspace.Param
open LeanCanny.ETR FiniteDrawing.FiniteZero Boundary Complexity
open Emit (ones)
noncomputable section

variable {k n d : ℕ} {f : Term} {F : (Fin k → ℝ) → (Fin n → ℝ) → ℝ}

theorem env_trunc (p : Fin k → ℝ) (t : ℝ) (x : Fin n → ℝ) :
    concat (k+1) n (Syntax.env p t x 0) (Formula.extend x) = Syntax.env p t x 0 := by
  funext j
  by_cases lo : j < k+1
  · simp [concat,lo]
  have ne : j ≠ k := by omega
  have h : ¬j < k := by omega
  rw [concat,ite_eq_right lo,Syntax.env,dite_eq_right h,ite_eq_right ne]
  by_cases mid : j < k+1+n
  · have lt : j-(k+1) < n := by omega
    simp [mid,Formula.extend,Syntax.extend,lt,show j-(k+1) < n+1 by omega]
  have le : ¬ j-(k+1) < n := by omega
  by_cases top : j-(k+1) < n+1 <;> simp [mid,Formula.extend,Syntax.extend,top,le]

theorem stationary_eq (ok : ∀ p t x y, f.eval (Syntax.env p t x y) = F p x)
    (p : Fin k → ℝ) {ε : ℝ} {x : Fin n → ℝ} (st : (ε,x) ∈ stationary d (F p)) :
    let t := (Boundary.weight d * ε)⁻¹
    ∀ i < n, Formula.extend x i ^ (2*d+1) =
      (Syntax.rhs k n d f i).eval (concat (k+1) n (Syntax.env p t x 0) (Formula.extend x)) := by
  intro t i hi
  let a : Fin n := ⟨i,hi⟩
  obtain ⟨q,hq,ev,e⟩ := Syntax.partials ok p x a
  have eq := critical_axis st a hq e
  change ε * x a ^ (2*d+1) = -(Boundary.weight d)⁻¹ * q 0 at eq
  have coord : x a ^ (2*d+1) = -t * Syntax.derivatives k n f p x a := by
    have he : 0 < ε := st.1
    apply mul_left_cancel₀ he.ne'
    rw [eq,ev]
    unfold t
    rw [mul_inv_rev,← mul_assoc ε,mul_neg,← mul_assoc,mul_inv_cancel₀ he.ne',one_mul]
  rw [env_trunc,Formula.extend,dite_eq_left hi,Syntax.rhs,ite_eq_left hi]
  change x a ^ (2*d+1) = (Term.mul _ (Diff.term (Syntax.slot k a.val) f)).eval (Syntax.env p t x 0)
  rw [Term.eval,Syntax.derivative_eq p t x 0 ok a,coord]
  simp [Term.eval]

#print axioms stationary_eq

end
end Bridge.Workspace.Param
