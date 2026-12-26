import SolverThom

namespace FiniteDrawing.FiniteZero.Thom
open Finset Polynomial
noncomputable section

abbrev Poly := Polynomial ℝ

variable {p q : Poly} {n m : ℕ}

def lc (p : Poly) := p.coeff (natDegree p)

theorem coeff_zero_above (p : Poly) {i : ℕ} (h : natDegree p < i) :
    p.coeff i = 0 := by
  by_contra ne
  have := mem_range.mp (degree_iff.mp (le_refl (natDegree p)) (mem_support_iff.mpr ne))
  omega

theorem lc_ne (hp : p ≠ 0) : lc p ≠ 0 := by
  obtain ⟨i,hi,e⟩ := Finset.exists_mem_eq_sup p.support (support_nonempty.mpr hp) id
  unfold lc natDegree
  rw [e]
  exact mem_support_iff.mp hi

def ExactDegree (p : Poly) (n : ℕ) := p.coeff n ≠ 0 ∧ ∀ i, n < i → p.coeff i = 0

theorem exact_degree (hp : p ≠ 0) : ExactDegree p (natDegree p) :=
  ⟨lc_ne hp, fun _ => coeff_zero_above _⟩

theorem ExactDegree.eq (h : ExactDegree p n) : natDegree p = n := by
  refine le_antisymm (degree_iff.mpr (fun i hi => mem_range.mpr
    (Nat.lt_succ_of_le (le_of_not_gt (fun lt => mem_support_iff.mp hi (h.2 i lt)))))) ?_
  exact le_sup (f:=id) (mem_support_iff.mpr h.1)

theorem coeff_product (p q : Poly) (i : ℕ) :
    (p*q).coeff i =
      ∑ a ∈ p.support, ∑ b ∈ q.support, if a+b = i then p.coeff a * q.coeff b else 0 := by
  simp [AddMonoidAlgebra.coeff_mul,Finsupp.sum,Polynomial.support]

theorem support_le {a : ℕ} (h : a ∈ p.support) : a ≤ natDegree p :=
  le_sup (f:=id) h

theorem top_product (hp : p ≠ 0) (hq : q ≠ 0) :
    (p*q).coeff (natDegree p + natDegree q) = lc p * lc q := by
  rw [coeff_product,sum_eq_single_of_mem _ (mem_support_iff.mpr (lc_ne hp))]
  · rw [sum_eq_single_of_mem _ (mem_support_iff.mpr (lc_ne hq)),ite_eq_left rfl]
    · rfl
    · intro b _ ne
      exact ite_eq_right (fun e => ne (Nat.add_left_cancel e))
  · intro a ha ne
    apply sum_eq_zero
    intro b hb
    have := support_le ha
    have := support_le hb
    exact ite_eq_right (by omega)

theorem product_above (h : natDegree p + natDegree q < n) : (p*q).coeff n = 0 := by
  rw [coeff_product]
  apply sum_eq_zero
  intro a ha
  apply sum_eq_zero
  intro b hb
  exact ite_eq_right (Nat.ne_of_lt ((Nat.add_le_add (support_le ha) (support_le hb)).trans_lt h))

theorem degree_product (hp : p ≠ 0) (hq : q ≠ 0) :
    natDegree (p*q) = natDegree p + natDegree q := by
  refine ExactDegree.eq ⟨?_, fun _ => product_above⟩
  rw [top_product hp hq]
  exact mul_ne_zero (lc_ne hp) (lc_ne hq)

theorem leading_product (hp : p ≠ 0) (hq : q ≠ 0) :
    lc (p*q) = lc p * lc q := by
  rw [lc,degree_product hp hq,top_product hp hq]

theorem product_ne (hp : p ≠ 0) (hq : q ≠ 0) : p*q ≠ 0 := by
  intro e
  have h := top_product hp hq
  rw [e] at h
  exact mul_ne_zero (lc_ne hp) (lc_ne hq) (by simpa using h.symm)

theorem degree_le_iff : natDegree p ≤ n ↔ ∀ i, n < i → p.coeff i = 0 := by
  refine ⟨fun h i lt => coeff_zero_above p (h.trans_lt lt),fun h => ?_⟩
  exact degree_iff.mpr fun i hi => mem_range.mpr (Nat.lt_succ_of_le
    (le_of_not_gt fun lt => mem_support_iff.mp hi (h i lt)))

theorem mono_exact (n : ℕ) {x : ℝ} (h : x ≠ 0) :
    ExactDegree (monomial n x) n := by
  refine ⟨by simp [h],?_⟩
  intro i hi
  simp [ne_of_lt hi]

#print axioms degree_product
#print axioms leading_product
end
end FiniteDrawing.FiniteZero.Thom
