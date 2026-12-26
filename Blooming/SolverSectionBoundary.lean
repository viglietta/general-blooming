import SolverSectionMachine
import SolverBoxBoundarySpace
import SolverParamProjection

namespace Bridge.Workspace.SectionTerms
open Complexity LeanCanny.ETR FiniteDrawing.FiniteZero FiniteDrawing.FiniteZero.Sweep
open Boundary.Syntax (env slot total total_eval env_low env_space)
open BoxSyntax (square minus square_eval minus_eval params vars DataP Spatial base)
open Emit (ones)

open BoxSyntax (Spec lift_space cost)
open BoxBoundary (region familyRegion)
noncomputable section

variable {X : Type} {s : X → Word} {n e : X → ℕ} {P t : X → Term}

theorem boxed {F : ∀ x, DataP (n x) (e x) → (Fin (n x) → ℝ) → (Fin 0 → ℝ) → ℝ}
    {H : ∀ x, (Fin (n x) → ℝ) → ℝ} (hn : Space s (fun x => ones (n x)))
    (he : Space s (fun x => ones (e x)))
    (hp : Space s (fun x => (P x).toData.toBits)) (ht : Space s (fun x => (t x).toData.toBits))
    (ok : ∀ x, Spec (n x) 0 (e x) (P x) (t x) (F x) (H x)) :
    ∃ M c, Short s M ∧ IntFamily s c ∧ ∀ x,
      (∃ u < (M x+1)^(params (n x) (e x)), c x u ≠ 0) ∧
        Param.Vanishes (params (n x) (e x)) (M x) (c x)
          (Boundary.feasible (BoxSyntax.cost (n x) 0 (e x) (P x) (t x))) := by
  have z := Space.unaryConst s 0
  exact Param.projection (BoxSyntax.params_space hn he) (BoxSyntax.vars_space hn z)
    (lift_space hn z he hp ht) (fun x => (ok x).encode)

def locus (n : ℕ) (p : Term) := {x | onVector n p x = 0}

theorem ordinary (hn : Space s (fun x => ones (n x)))
    (hp : Space s (fun x => (P x).toData.toBits)) (ht : Space s (fun x => (t x).toData.toBits)) :
    ∃ M c, Short s M ∧ IntFamily s c ∧ ∀ x,
      (∃ u < (M x+1)^(n x+2), c x u ≠ 0) ∧
      BoxBoundary.Vanishes (region (locus (n x) (P x)) (onVector (n x) (t x))) (M x) (c x) := by
  obtain ⟨M,c,hM,hc,h⟩ := boxed hn (Space.unaryConst s 0)
    (first_space hn hp) (first_space hn ht) (fun x => first_spec (n x) (P x) (t x))
  refine ⟨M,c,hM,hc,fun x => ⟨(h x).1,?_⟩⟩
  have eq := BoxSyntax.region_eq (K:=locus (n x) (P x)) (first_spec (n x) (P x) (t x))
    (by intro z; simp [locus])
  rw [← eq]
  exact (h x).2

theorem paired (hn : Space s (fun x => ones (n x)))
    (hp : Space s (fun x => (P x).toData.toBits)) (ht : Space s (fun x => (t x).toData.toBits)) :
    ∃ M c, Short s M ∧ IntFamily s c ∧ ∀ x,
      (∃ u < (M x+1)^(n x+n x+3), c x u ≠ 0) ∧
      BoxBoundary.Vanishes (familyRegion (pairSet (locus (n x) (P x)) (onVector (n x) (t x)))
        (pairedCost (n x))) (M x) (c x) := by
  obtain ⟨M,c,hM,hc,h⟩ := boxed (hn.unaryAdd hn) (Space.unaryConst s 1)
    (both_space hn hp ht) (distance_space hn) (fun x => both_spec (n x) (P x) (t x))
  refine ⟨M,c,hM,hc,fun x => ⟨(h x).1,?_⟩⟩
  have eq := BoxSyntax.family_eq
    (K:=pairSet (locus (n x) (P x)) (onVector (n x) (t x)))
    (F:=fun a z _ => energy (onVector (n x) (P x)) (onVector (n x) (t x)) a z)
    (both_spec (n x) (P x) (t x)) (by intro a z; simp [energy_zero,locus])
  rw [← eq]
  exact (h x).2

#print axioms ordinary
#print axioms paired
end
end Bridge.Workspace.SectionTerms
