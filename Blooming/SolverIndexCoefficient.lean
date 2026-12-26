import SolverIndexSum
import SolverPolyAccess
import SolverWalkProduct

namespace FiniteDrawing.FiniteZero.Thom
open Bridge.Workspace Complexity Finset
noncomputable section
open scoped Classical

variable {X : Type} {s : X → Word} {D t : X → ℕ} {P Q S V : X → Poly}

theorem signed_integer_space {b : X → ℤ} (a : ExactInt s b) :
    ExactInt s (fun x => signed (b x : ℝ)) := by
  have zero := ExactInt.const s 0
  apply (ExactInt.cond a.sign (ExactInt.const s (-1))
    (ExactInt.cond (a.eq_bit zero) zero (ExactInt.const s 1))).change
  intro x
  simp [signed_eq]

theorem PolyAccess.sign (hp : PolyAccess s P) (ht : Short s t) :
    ExactInt s (fun x => signed ((P x).coeff (t x))) := by
  obtain ⟨f,h,e⟩ := hp
  exact (signed_integer_space (h.get ht)).change (fun x => by rw [e])

theorem contribution_space (hp : PolyAccess s P) (hs : PolyAccess s S) (hv : PolyAccess s V)
    (hd : Short s D) (ht : Short s t) (dp : ∀ x, natDegree (P x) ≤ D x)
    (a : ∀ x, Pick (P x) (Q x) (t x) (S x) (V x))
    (test : Space s (fun x => [decide (Skipped (P x) (Q x) (t x))])) :
    ExactInt s (fun x => contribution (P x) (Q x) (t x) (S x) (V x)) := by
  have d := hp.degree hd dp
  have v := hv.degree d (by
    intro x
    rcases (a x).ok.2.2 with eq|lt
    · simp [eq,natDegree]
    · omega)
  have parity := (((d.sub v).add ht).mod).zero_bit
  have sign := ((hp.sign d).mul (hs.sign ht)).mul (hv.sign v)
  have zero := ExactInt.const s 0
  apply (ExactInt.cond test zero (ExactInt.cond parity zero sign)).change
  intro x
  simp [contribution,signed_mul,lc]

#print axioms contribution_space
end
end FiniteDrawing.FiniteZero.Thom
