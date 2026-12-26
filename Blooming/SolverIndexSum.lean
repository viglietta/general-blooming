import SolverPolyContribution

namespace FiniteDrawing.FiniteZero.Thom
open Finset Polynomial
noncomputable section
open scoped Classical

structure IndexLaws (I : Poly → Poly → ℤ) : Prop where
  zero : ∀ p, p ≠ 0 → I p 0 = 0
  reduce : ∀ p q a, p ≠ 0 → I p (q-a*p) = I p q
  step : ∀ p q a, p ≠ 0 → q ≠ 0 → I p q = jump p q + I q (a*q-p)

variable {P Q : Poly} {I : Poly → Poly → ℤ}

theorem index_scan (law : IndexLaws I) (nz : P ≠ 0) {S V : ℕ → Poly}
    (pick : ∀ t < natDegree P, Pick P Q t (S t) (V t)) {p v r w : Poly} (h : Frame P Q p v r w) :
    I p r = ∑ t ∈ range (natDegree p), contribution P Q t (S t) (V t) := by
  let f (t : ℕ) := contribution P Q t (S t) (V t)
  induction p using WellFounded.induction (measure natDegree).wf generalizing v r w with
  | h p ih =>
    by_cases nr : r = 0
    · subst r
      rw [law.zero p h.nz]
      symm
      apply sum_eq_zero
      intro t ht
      obtain ⟨c,e,_⟩ := h.multiple nz (mem_range.mp ht) (.inl rfl) (pick t ((mem_range.mp ht).trans_le (by have := h.balance; omega))).ok
      simp [contribution,e,signed_eq]
    have lo := h.lower.resolve_left nr
    obtain ⟨a,ha⟩ := signed_divide p nr
    have next := ih r lo (h.step nr ha)
    have stop : ∑ t ∈ range (natDegree p), f t = ∑ t ∈ range (natDegree r+1), f t := by
      symm
      apply sum_subset (range_mono lo)
      intro t ht outside
      have l := Nat.le_of_not_lt (mt mem_range.mpr outside)
      have sk : Skipped P Q t :=
        ⟨r,w,h.admit (by omega) (mem_range.mp ht),nr,l⟩
      simp [f,contribution,sk]
    rw [law.step p r a h.nz nr,next]
    change _ = ∑ t ∈ range (natDegree p), f t
    rw [stop,sum_range_succ,add_comm]
    exact congrArg ((∑ t ∈ range (natDegree r), f t) + ·) (h.read nz nr (pick _ (lo.trans_le (by have := h.balance; omega)))).symm

theorem index_sum (law : IndexLaws I) (nz : P ≠ 0) {S V : ℕ → Poly}
    (pick : ∀ t < natDegree P, Pick P Q t (S t) (V t)) :
    I P Q = ∑ t ∈ range (natDegree P), contribution P Q t (S t) (V t) := by
  obtain ⟨r,h⟩ := start_frame nz Q
  obtain ⟨u,e⟩ := h.curr
  rw [← index_scan law nz pick h,e,one_mul,add_comm,← law.reduce P Q (-u) nz,neg_mul,sub_neg_eq_add]

#print axioms index_sum
end
end FiniteDrawing.FiniteZero.Thom
