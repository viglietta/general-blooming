import SolverParamBoundary

namespace Bridge.Workspace.Param
open LeanCanny LeanCanny.ETR FiniteDrawing.FiniteZero.Boundary Complexity
open Emit (ones)
noncomputable section

theorem env_cont (k n : ℕ) : Continuous
    (fun w : (Fin k → ℝ) × (Fin n → ℝ) => Syntax.env w.1 0 w.2 0) := by
  apply continuous_pi
  intro j
  by_cases lo : j < k
  · simp only [Syntax.env,dite_eq_left lo]
    exact (continuous_apply _).comp continuous_fst
  by_cases mid : j = k
  · simp only [Syntax.env,dite_eq_right lo,ite_eq_left mid]
    exact continuous_const
  simp only [Syntax.env,dite_eq_right lo,ite_eq_right mid,Formula.extend]
  split
  · unfold Syntax.extend
    split
    · exact (continuous_apply _).comp continuous_snd
    · exact continuous_const
  · exact continuous_const

variable {X : Type} {s : X → Word} {k n : X → ℕ} {f : X → Term}
    {F : ∀ x, (Fin (k x) → ℝ) → (Fin (n x) → ℝ) → ℝ}

theorem projection (hk : Space s (fun x => ones (k x))) (hn : Space s (fun x => ones (n x)))
    (hf : Space s (fun x => (f x).toData.toBits))
    (ok : ∀ x p t z y, (f x).eval (Syntax.env p t z y) = F x p z) :
    ∃ M c, Short s M ∧ IntFamily s c ∧ ∀ x, (∃ u < (M x+1)^(k x), c x u ≠ 0) ∧
      Vanishes (k x) (M x) (c x) (feasible (F x)) := by
  let g := fun x => (f x).mul (f x)
  let G := fun x p z => F x p z * F x p z
  let d := fun x => (g x).toData.size + 2
  have hg : Space s (fun x => (g x).toData.toBits) := hf.mulTerm hf
  have hd : Space s (fun x => ones (d x)) := by
    apply (hg.unaryLength.unaryAdd (Space.unaryConst s 2)).change
    intro x
    rw [Data.length_toBits]
  have eq (x p t z y) : (g x).eval (Syntax.env p t z y) = G x p z := by
    rw [show g x = (f x).mul (f x) from rfl,Term.eval,ok]
  have cont (x) : Continuous (fun w : (Fin (k x) → ℝ) × (Fin (n x) → ℝ) => G x w.1 w.2) := by
    have h := (Syntax.base_degree (g x)).continuous.comp (env_cont (k x) (n x))
    simpa only [Function.comp_def,eq] using h
  obtain ⟨hM,c,hc,h⟩ := boundary_space hk hn hd hg (by intro x; unfold d; omega)
    eq cont (fun _ _ _ => mul_self_nonneg _)
  refine ⟨_,c,hM,hc,fun x => ⟨(h x).1,?_⟩⟩
  have same : feasible (F x) = feasible (G x) := by
    ext p
    simp [feasible,G]
  rw [same]
  exact (h x).2

#print axioms projection
end
end Bridge.Workspace.Param
