import SolverSectionBoundary

namespace Bridge.Workspace.SectionTerms
open Complexity LeanCanny.ETR FiniteDrawing.FiniteZero FiniteDrawing.FiniteZero.Sweep
open Boundary.Syntax (env slot total total_eval env_low env_space)
open BoxSyntax (square minus square_eval minus_eval params vars DataP Spatial base)
open Emit (ones)

open Thom
noncomputable section

theorem degree (n : ℕ) (P : Term) : Degree P.toData.size (onVector n P) := by
  apply Boundary.Syntax.substitute (Boundary.Syntax.base_degree P) (v:=Formula.extend)
  intro i
  by_cases h : i < n
  · simp only [Formula.extend,dite_eq_left h]
    exact .coord _
  · simp only [Formula.extend,dite_eq_right h]
    exact (Degree.const _).raise (by decide)

variable {X : Type} {s : X → Word} {n : X → ℕ} {P t : X → Term}

theorem effective_cuts (hn : Space s (fun x => ones (n x)))
    (hp : Space s (fun x => (P x).toData.toBits)) (ht : Space s (fun x => (t x).toData.toBits)) :
    ∃ q D, PolyAccess s q ∧ Short s D ∧ ∀ x, q x ≠ 0 ∧ natDegree (q x) ≤ D x ∧
      {a | (q x).eval a = 0}.Finite ∧ {a | (q x).eval a = 0}.ncard ≤ D x ∧
      (IsCompact (locus (n x) (P x)) → ∀ I : Set ℝ, IsOpen I →
        (∀ v ∈ I, (q x).eval v ≠ 0) →
        Regular (locus (n x) (P x)) (onVector (n x) (t x)) I) := by
  obtain ⟨L,p,hL,hp',a⟩ := ordinary hn hp ht
  obtain ⟨M,c,hM,hc,b⟩ := paired hn hp ht
  let q := fun x => BoxBoundary.cuts (n x) (L x) (M x) (p x) (c x)
  refine ⟨q,_,BoxBoundary.cuts_space hn hL hM hp' hc,hL.add hM,fun x => ?_⟩
  have ne : q x ≠ 0 := BoxBoundary.cuts_ne (a x).1 (b x).1
  have le : natDegree (q x) ≤ L x + M x := BoxBoundary.cuts_degree _ _ _ _ _
  have card := root_count (d:=L x+M x) (f:=(q x).coeff) ⟨_,le,lc_ne ne⟩
  simp only [← eval_value le] at card
  refine ⟨ne,le,card.1,card.2,?_⟩
  intro comp I op clear
  exact BoxBoundary.cuts_regular (degree (n x) (P x)) comp
    (degree (n x) (t x)).continuous.continuousOn (BoxBoundary.realizes_region _ _)
    (BoxBoundary.realizes_family _ _) (a x).2 (b x).2 (a x).1 (b x).1 op clear

#print axioms effective_cuts
end
end Bridge.Workspace.SectionTerms
