import SolverPolyDivision

namespace FiniteDrawing.FiniteZero.Thom
open Polynomial
noncomputable section

variable {p q : Poly}

theorem cancel_top (hp : p ≠ 0) (hq : q ≠ 0) (h : natDegree q ≤ natDegree p) :
    ∃ a : Poly, p-a*q = 0 ∨ natDegree (p-a*q) < natDegree p := by
  let k := natDegree p - natDegree q
  let a : Poly := monomial k (lc p / lc q)
  have ne := div_ne_zero (lc_ne hp) (lc_ne hq)
  have nz : a ≠ 0 := fun e => ne ((monomial_eq_zero_iff _ _).mp e)
  have da : natDegree a = k := (mono_exact k ne).eq
  have la : lc a = lc p / lc q := by rw [lc,da]; simp [a]
  have dd : natDegree (a*q) = natDegree p := by rw [degree_product nz hq,da,Nat.sub_add_cancel h]
  have ll : lc (a*q) = lc p := by rw [leading_product nz hq,la,div_mul_cancel₀ _ (lc_ne hq)]
  refine ⟨a,less_degree ?_⟩
  intro i hi
  rw [coeff_sub]
  rcases hi.eq_or_lt with e|lt
  · subst i
    unfold lc at ll
    rw [dd] at ll
    exact sub_eq_zero.mpr ll.symm
  · rw [coeff_zero_above p lt,coeff_zero_above _ (dd.trans_lt lt),sub_zero]

theorem divide_poly (p : Poly) (hq : q ≠ 0) :
    ∃ a : Poly, p-a*q = 0 ∨ natDegree (p-a*q) < natDegree q := by
  induction p using WellFounded.induction (measure natDegree).wf with
  | h p ih =>
    by_cases e : p = 0
    · exact ⟨0,.inl (by simp [e])⟩
    rcases lt_or_ge (natDegree p) (natDegree q) with lt|ge
    · exact ⟨0,.inr (by simpa using lt)⟩
    obtain ⟨a,z|lt⟩ := cancel_top e hq ge
    · exact ⟨a,.inl z⟩
    obtain ⟨b,hb⟩ := ih (p-a*q) lt
    refine ⟨a+b,?_⟩
    rw [add_mul,← sub_sub]
    exact hb

theorem degree_minus (p : Poly) : natDegree (-p) = natDegree p := by
  simp [natDegree,Polynomial.support]

theorem signed_divide (p : Poly) (hq : q ≠ 0) :
    ∃ a : Poly, a*q-p = 0 ∨ natDegree (a*q-p) < natDegree q := by
  obtain ⟨a,h⟩ := divide_poly p hq
  refine ⟨a,?_⟩
  rw [← neg_sub p,degree_minus,neg_eq_zero]
  exact h

#print axioms signed_divide
end
end FiniteDrawing.FiniteZero.Thom
