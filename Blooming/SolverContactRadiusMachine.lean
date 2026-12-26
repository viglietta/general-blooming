import SolverContactRadiusTerms
import SolverContactRadiusLaw

namespace FiniteDrawing.FiniteZero.ContactRadius.Layout
open Complexity Bridge.Workspace LeanCanny.ETR
open BoxSyntax (square_space minus_space params_space params)
open Bridge.Emit (ones)
noncomputable section

theorem family (n m : ℕ) (P Q H J : Term) :
    Family (dim n m) (polynomial n m P Q H J) (objectiveTerm n m)
      (energy n m P Q H J) (objective n m) :=
  ⟨fun p a z b => polynomial_eval p a z b _ _ _ _,fun p a z b => objective_eval p a z b⟩

variable {X : Type} {s : X → Word} {n m : X → ℕ} {P Q H J : X → Term}

theorem dim_space (hn : Space s (fun x => ones (n x))) (hm : Space s (fun x => ones (m x))) :
    Space s (fun x => ones (dim (n x) (m x))) :=
  ((hn.unaryAdd hn).unaryAdd hm).unarySucc.unarySucc.unarySucc

theorem part_space (hp : Space s (fun x => (P x).toData.toBits))
    (hh : Space s (fun x => (H x).toData.toBits))
    (he : Space s (fun x => (Q x).toData.toBits))
    (hr : Space s (fun x => (J x).toData.toBits)) :
    Space s (fun x => (partTerm (P x) (H x) (Q x) (J x)).toData.toBits) :=
  (square_space hp).addTerm (square_space (minus_space (hh.addTerm (square_space he)) hr))

theorem objective_space (hn : Space s (fun x => ones (n x))) (hm : Space s (fun x => ones (m x))) :
    Space s (fun x => (objectiveTerm (n x) (m x)).toData.toBits) := by
  have off := (params_space (dim_space hn hm) (Space.unaryConst s 2)).unarySucc
  exact square_space (off.unaryAdd ((hn.unaryAdd hn).unaryAdd hm)).variableTerm

theorem side_space (hn : Space s (fun x => ones (n x))) (hm : Space s (fun x => ones (m x))) :
    Space s (fun x => (Boundary.Syntax.total (sideTerm (n x) (m x)) (m x)).toData.toBits) := by
  have off := (params_space (dim_space hn hm) (Space.unaryConst s 2)).unarySucc
  apply Boundary.Syntax.total_space (f:=fun x => sideTerm (n x) (m x)) hm
  intro Y u x i ctx hi
  have o := off.lift x ctx
  have d := hn.lift x ctx
  have gap := square_space (minus_space (o.unaryAdd hi).variableTerm
    (o.unaryAdd (d.unaryAdd hi)).variableTerm)
  have slack := square_space (o.unaryAdd ((d.unaryAdd d).unaryAdd hi)).variableTerm
  exact square_space (minus_space ((objective_space hn hm).lift x ctx)
    (gap.addTerm slack))

theorem polynomial_space (hn : Space s (fun x => ones (n x))) (hm : Space s (fun x => ones (m x)))
    (hp : Space s (fun x => (P x).toData.toBits)) (hq : Space s (fun x => (Q x).toData.toBits))
    (hh : Space s (fun x => (H x).toData.toBits)) (hj : Space s (fun x => (J x).toData.toBits)) :
    Space s (fun x => (polynomial (n x) (m x) (P x) (Q x) (H x) (J x)).toData.toBits) := by
  have d := dim_space hn hm
  have args := params_space d (Space.unaryConst s 2)
  have head := (hn.unaryAdd hn).unaryAdd hm
  have z := Space.unaryConst s 0
  have l := part_space (SectionTerms.applyAt_space hn args z hp)
    (SectionTerms.applyAt_space hn args z hh)
    (args.unarySucc.unaryAdd head.unarySucc).variableTerm
    d.unarySucc.unarySucc.variableTerm
  have r := part_space (SectionTerms.applyAt_space hn args hn hq)
    (SectionTerms.applyAt_space hn args hn hj)
    (args.unarySucc.unaryAdd head.unarySucc.unarySucc).variableTerm
    d.unarySucc.unarySucc.unarySucc.variableTerm
  exact l.addTerm (r.addTerm (side_space hn hm))

open SectionTerms (locus onVector)

def familySet {n m : ℕ} (le : m ≤ n) (P Q H J : Term) :=
  points le (locus n P) (locus n Q) (onVector n H) (onVector n J)

theorem laws (hn : Space s (fun x => ones (n x))) (hm : Space s (fun x => ones (m x)))
    (hp : Space s (fun x => (P x).toData.toBits)) (hq : Space s (fun x => (Q x).toData.toBits))
    (hh : Space s (fun x => (H x).toData.toBits)) (hj : Space s (fun x => (J x).toData.toBits))
    (le : ∀ x, m x ≤ n x) :
    ∃ M h : X → ℕ, Short s M ∧ Short s h ∧ ∀ x,
      Law (familySet (le x) (P x) (Q x) (H x) (J x))
        (objective (n x) (m x)) (M x) (h x) :=
  effective (T:=fun x => familySet (le x) (P x) (Q x) (H x) (J x))
    (F:=fun x => energy (n x) (m x) (P x) (Q x) (H x) (J x))
    (v:=fun x => objective (n x) (m x))
    (dim_space hn hm) (polynomial_space hn hm hp hq hh hj) (objective_space hn hm)
    (fun _x => family _ _ _ _ _ _) (fun x => points_iff (le x) _ _ _ _)

#print axioms polynomial_space
#print axioms laws
end
end FiniteDrawing.FiniteZero.ContactRadius.Layout
