import SolverPatches
import SolverLimit
import SolverGlobal
import SolverDegreeBound

namespace FiniteDrawing.FiniteZero
open Signs Set LeanCanny.ETR

variable {ι : Type} [Fintype ι] {d : ℕ} {P : (ι → ℝ) → ℝ}

theorem compact_join (hp : Degree d P) (comp : IsCompact {x | P x = 0})
    (x y : {x | P x = 0}) (hy : y ∈ connectedComponent x) :
    JoinedIn {x | P x = 0} x.val y.val := by
  have pre := (isPreconnected_connectedComponent (x := x)).image
    Subtype.val continuous_subtypeVal.continuousOn
  exact mesh_join comp.isClosed (pi_arcs ι) (mesh_exists hp comp)
    (by rintro _ ⟨w,_,rfl⟩; exact w.property) pre
    ⟨x,mem_connectedComponent,rfl⟩ ⟨y,hy,rfl⟩

theorem polynomial_few (hp : PolynomialFn P) : Few {z | P z = 0} :=
  few_of_join compact_join hp

theorem polynomial_bound (hp : Degree d P) :
    ∃ t : Set (ι → ℝ), t.Finite ∧ t.ncard ≤ (2*(2*d+4)+1)^(2*Fintype.card ι) ∧
      t ⊆ {x | P x = 0} ∧ ∀ a ∈ {x | P x = 0}, ∃ x ∈ t, JoinedIn {x | P x = 0} x a := by
  simpa only [Fintype.card_sum, two_mul] using few_bound_of_join compact_join hp

theorem local_finite (n : ℕ) (f : Formula) : LocalFinite n f :=
  localFinite_of_few polynomial_few n f

#print axioms compact_join
#print axioms polynomial_few
#print axioms polynomial_bound
#print axioms local_finite
end FiniteDrawing.FiniteZero
