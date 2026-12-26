import SolverCatalog
import SolverQueryLaw
import SolverIndex

namespace FiniteDrawing.FiniteZero.Thom
open Bridge.Workspace Complexity
noncomputable section
open scoped Classical

variable {X : Type} {s : X → Word} {P Q : X → Poly} {d D i : X → ℕ}

theorem PolyAccess.read_root
    (hp : PolyAccess s P) (hq : PolyAccess s Q)
    (hd : Short s d) (hD : Short s D)
    (dp : ∀ x, natDegree (P x) ≤ d x) (dq : ∀ x, natDegree (Q x) ≤ D x)
    (nz : ∀ x, P x ≠ 0) (hi : Short s i) :
    ExactInt s (fun x => signed ((Q x).eval (rootAt (d x) (P x).coeff (i x)))) := by
  have h : RootMoments s d (fun x => (P x).coeff) (fun x a => signed ((Q x).eval a))
      (fun x => rootSet (P x)) :=
    hp.moments index_laws (fun p w _ => index_derivative p w) hq hd hD dp dq nz
  have good (x) := coeff_ne (nz x) (dp x)
  have roots (x a) : a ∈ rootSet (P x) ↔ value (d x) (P x).coeff a = 0 := by
    rw [mem_rootSet (nz x),eval_value (dp x)]
  have live := h.canonical_occupied hd good roots hi
  have out := h.read_space hd good roots hi (fun _ _ _ => ternary _)
  apply (ExactInt.cond live out (hq.sign (Short.const _ 0))).change
  intro x
  by_cases e : occupied (d x) (P x).coeff (modulus (d x) (P x).coeff) (i x)
  · simp [e,readLabel]
  · simp [e,rootAt,value_at_zero]

#print axioms PolyAccess.read_root
end
end FiniteDrawing.FiniteZero.Thom
