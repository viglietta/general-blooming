import SolverThomOrderSpace

namespace FiniteDrawing.FiniteZero.Thom
open Complexity Bridge.Workspace
open scoped Classical

theorem PolyAccess.root_occupied {X : Type} {s : X → Word} {P : X → Poly}
    {d i : X → ℕ} (hp : PolyAccess s P) (hd : Short s d) (dp : ∀ x, natDegree (P x) ≤ d x)
    (nz : ∀ x, P x ≠ 0) (hi : Short s i) :
    Space s (fun x => [decide (occupied (d x) (P x).coeff
      (modulus (d x) (P x).coeff) (i x))]) := by
  have h : RootMoments s d (fun x => (P x).coeff) (fun x a => signed ((P x).eval a))
      (fun x => rootSet (P x)) :=
    hp.moments index_laws (fun p w _ => index_derivative p w) hp hd hd dp dp nz
  have roots (x a) : a ∈ rootSet (P x) ↔ value (d x) (P x).coeff a = 0 := by
    rw [mem_rootSet (nz x),eval_value (dp x)]
  exact h.canonical_occupied hd (fun x => coeff_ne (nz x) (dp x)) roots hi

#print axioms PolyAccess.root_occupied
end FiniteDrawing.FiniteZero.Thom

namespace Bridge.Workspace.Space
open Complexity
variable {X : Type} {s : X → Word} {P Q : X → Prop} [DecidablePred P] [DecidablePred Q]

theorem andDecide (hp : Space s (fun x => [decide (P x)]))
    (hq : Space s (fun x => [decide (Q x)])) :
    Space s (fun x => [decide (P x ∧ Q x)]) := by
  apply ((Short.of_bit hp).mul (Short.of_bit hq)).as_bit.change
  intro x
  by_cases a : P x <;> by_cases b : Q x <;> simp [a,b]

theorem notDecide (hp : Space s (fun x => [decide (P x)])) :
    Space s (fun x => [decide (¬ P x)]) := by
  apply (Short.of_bit hp).zero_bit.change
  intro x
  by_cases a : P x <;> simp [a]

end Bridge.Workspace.Space
