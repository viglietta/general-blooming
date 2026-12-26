import SolverPolyDegree

namespace FiniteDrawing.FiniteZero.Thom
open Finset Polynomial
noncomputable section

def Admissible (P Q : Poly) (t : ℕ) (S V : Poly) :=
  (∃ U : Poly, S = U*P+V*Q) ∧ natDegree S ≤ t ∧ (V = 0 ∨ natDegree V+t < natDegree P)

variable {p q : Poly} {n : ℕ}

theorem degree_top (h : natDegree p < natDegree q) :
    natDegree (q-p) = natDegree q ∧ lc (q-p) = lc q := by
  have ne : q ≠ 0 := by
    rintro rfl
    simp [natDegree] at h
  have top : (q-p).coeff (natDegree q) = lc q := by
    rw [coeff_sub,coeff_zero_above p h,sub_zero]
    rfl
  have d : ExactDegree (q-p) (natDegree q) := by
    refine ⟨?_,fun i hi => ?_⟩
    · rw [top]
      exact lc_ne ne
    · rw [coeff_sub,coeff_zero_above q hi,coeff_zero_above p (h.trans hi),sub_zero]
  exact ⟨d.eq,by rw [lc,d.eq,top]⟩

theorem less_degree (h : ∀ i, n ≤ i → p.coeff i = 0) :
    p = 0 ∨ natDegree p < n := by
  by_cases e : p = 0
  · exact .inl e
  · exact .inr (lt_of_not_ge fun le => lc_ne e (h _ le))

end
end FiniteDrawing.FiniteZero.Thom
