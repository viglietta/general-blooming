import SolverTriangularBox
import SolverTriangularBoundary
import SolverParamProjection

namespace Bridge.Workspace.Triangular.BoxCut
open Complexity LeanCanny LeanCanny.ETR FiniteDrawing.FiniteZero.Boundary
open Bridge.Emit (ones)
open Finset
noncomputable section

variable {X : Type} {s : X → Word} {a k d n : X → ℕ} {f : X → Term}
    {F : ∀ x, (Fin (d x) → ℝ) → (Fin (n x) → ℝ) → ℝ}

theorem project (hd : Space s (fun x => ones (d x))) (hn : Space s (fun x => ones (n x)))
    (hf : Space s (fun x => (f x).toData.toBits)) (dim : ∀ x, d x = a x + k x)
    (ok : ∀ x p t z y, (f x).eval (Syntax.env p t z y) = F x p z)
    (pos : ∀ x p z, 0 ≤ F x p z) :
    ∃ M N c, Short s M ∧ Short s N ∧ Walk.Entries s c ∧ ∀ x,
      Projected (a x) (k x) (M x) (N x) (c x)
        (fun z => feasible (fun p => F x (join (d x) z p))) := by
  let r := fun x => (f x).toData.size + 2
  have hr : Space s (fun x => ones (r x)) := by
    apply (hf.unaryLength.unaryAdd (Space.unaryConst s 2)).change
    intro x
    rw [Data.length_toBits]
  obtain ⟨M,N,c,hM,hN,hc,spec⟩ := Symbolic.stable_space hd hn hr hf (by intro x; unfold r; omega)
  refine ⟨M,N,c,hM,hN,hc,fun x z => ?_⟩
  have cont : Continuous (fun w : (Fin (d x) → ℝ) × (Fin (n x) → ℝ) => F x w.1 w.2) := by
    have h := (Syntax.base_degree (f x)).continuous.comp (Param.env_cont (d x) (n x))
    simpa only [Function.comp_def,ok] using h
  obtain ⟨i,hi,j,hj,⟨p,ne⟩,zero⟩ := Symbolic.fiber _ (join_cont (a x) (d x) z)
    (ok x) cont (pos x) (spec x).2 (spec x).1
  refine ⟨i,hi,j,hj,?_,?_⟩
  · rw [split_coeff (dim x)] at ne
    by_contra! bad
    exact ne (sum_eq_zero fun u hu => by rw [bad _ (mem_range.mp hu),zero_mul])
  · intro q fr
    rw [← split_coeff (dim x)]
    exact zero q fr

#print axioms project
end
end Bridge.Workspace.Triangular.BoxCut
