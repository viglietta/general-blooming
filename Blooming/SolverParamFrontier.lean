import SolverBoundarySyntaxDegree
import SolverBoundaryStationaryTop
import SolverParamGrid
import SolverParamSplitNonzero

namespace Bridge.Workspace.Param
open FiniteDrawing.FiniteZero.Boundary
open LeanCanny.ETR
noncomputable section

variable {k n d M N a b : ℕ} {f : Term} {F : (Fin k → ℝ) → (Fin n → ℝ) → ℝ}

def Relation (k n d M N : ℕ) (f : Term) (c : Polar.Table) : Prop :=
  ∀ T z, (∀ i < n+1, z i ^ (2*d+1) =
    (Syntax.rhs k n d f i).eval (concat (k+1) (n+1) T z)) →
    Polar.H (k+1) M N c 0 T (z n) = 0

def Vanishes (k M : ℕ) (c : ℕ → ℤ) (P : Set (Fin k → ℝ)) : Prop :=
  ∀ p ∈ frontier P, (∑ u ∈ Finset.range ((M+1)^k),
    (c u : ℝ) * Polar.mon k (Formula.extend p) (Rewrite.digits M u)) = 0

theorem env_concat (p : Fin k → ℝ) (t : ℝ) (x : Fin n → ℝ) (y : ℝ) :
    concat (k+1) (n+1) (Syntax.env p t x y) (Formula.extend (Syntax.extend x y)) =
    Syntax.env p t x y := by
  funext j
  by_cases lo : j < k+1
  · simp [concat,lo]
  have ne : j ≠ k := by omega
  have h : ¬j < k := by omega
  rw [concat,ite_eq_right lo,Syntax.env,dite_eq_right h,ite_eq_right ne]
  split
  · rfl
  · rename_i hi
    simp [Formula.extend,show ¬j-(k+1) < n+1 by omega]

theorem boundary {c : Polar.Table}
    (ok : ∀ p t x y, f.eval (Syntax.env p t x y) = F p x)
    (cf : Continuous (fun w : (Fin k → ℝ) × (Fin n → ℝ) => F w.1 w.2))
    (pos : ∀ p x, 0 ≤ F p x) (rel : Relation k n d M N f c) (lead : Leading k M N c a b) :
    Vanishes k M (fun u => c (a*(M+1)^k+u) b) (feasible F) := by
  have law (p t x y) (h : System F d (Syntax.derivatives k n f) p t x y) :
      eval2 M N (coeff M c) p t y = 0 := by
    let T := Syntax.env p t x y
    let z := Formula.extend (Syntax.extend x y)
    have he (i) (hi : i < n+1) : z i ^ (2*d+1) =
        (Syntax.rhs k n d f i).eval (concat (k+1) (n+1) T z) := by
      unfold T z
      rw [env_concat,Formula.extend,dite_eq_left hi]
      exact Syntax.rhs_system p t x y ok h ⟨i,hi⟩
    have last : z n = y := by simp [z,Formula.extend,Syntax.extend]
    have eq := rel T z he
    rw [last,split_H M N c p t y T (Syntax.env_low p t x y) (Syntax.env_multiplier p t x y)] at eq
    exact eq
  intro p front
  exact top_coeff (coeff_cont k M c) lead.left lead.right lead.above
    (frontier_relation F d (Syntax.derivatives k n f) cf pos (Syntax.partials ok)
      (eval2 M N (coeff M c)) law front)

#print axioms boundary

end
end Bridge.Workspace.Param
