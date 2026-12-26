import SolverRationalAccess
import SolverRootSpace

namespace FiniteDrawing.FiniteZero.Thom.Rational
open LeanCanny LeanCanny.ETR Finset Bridge.Workspace Complexity
noncomputable section

variable {X : Type} {s : X → Word} {t : X → Term}
    {N : X → ℕ → Poly} {D P : X → Poly} {M d i : X → ℕ}
    (ht : Space s (fun x => (t x).toData.toBits))
    (hn : PolyFamily s N) (hd : PolyAccess s D) (hm : Short s M)
    (bn : ∀ x j, natDegree (N x j) ≤ M x) (bd : ∀ x, natDegree (D x) ≤ M x)
    (hp : PolyAccess s P) (hdeg : Short s d) (dp : ∀ x, natDegree (P x) ≤ d x)
    (nz : ∀ x, P x ≠ 0) (hi : Short s i)

include ht hn hd hm bn bd hp hdeg dp nz hi

theorem read (den : ∀ x, (D x).eval (rootAt (d x) (P x).coeff (i x)) ≠ 0) :
    ExactInt s (fun x => signed ((t x).eval (fun j =>
      (N x j).eval (rootAt (d x) (P x).coeff (i x)) /
      (D x).eval (rootAt (d x) (P x).coeff (i x))))) := by
  obtain ⟨Q,hq,dq,eq⟩ := compose (N:=N) ht hn hd hm bn bd
  exact (hp.read_root hq hdeg (cap_space ht hm) dp dq nz hi).change
    (fun x => eq x _ (den x))

theorem read_total :
    ExactInt s (fun x => signed ((t x).eval (fun j =>
      (N x j).eval (rootAt (d x) (P x).coeff (i x)) /
      (D x).eval (rootAt (d x) (P x).coeff (i x))))) := by
  obtain ⟨Q,hq,dq,eq⟩ := compose (N:=N) ht hn hd hm bn bd
  have main := hp.read_root hq hdeg (cap_space ht hm) dp dq nz hi
  have dval := hp.read_root hd hdeg hm dp bd nz hi
  have zeros : IntFamily s (fun _ _ => (0:ℤ)) := by
    intro Y u _ _ _ _
    exact ExactInt.const u 0
  have base := signed_integer_space (ReadTerm.term_space (z:=fun _ _ => 0) ht zeros)
  apply (ExactInt.cond (dval.eq_bit (ExactInt.const s 0)) base main).change
  intro x
  by_cases h : (D x).eval (rootAt (d x) (P x).coeff (i x)) = 0
  · simp [h,signed_eq,eval_cast]
  · have ne : signed ((D x).eval (rootAt (d x) (P x).coeff (i x))) ≠ 0 := by
      rw [signed_eq]
      split <;> simp
    simp only [decide_eq_true_eq,ite_eq_right ne]
    exact eq x _ h

#print axioms read
#print axioms read_total
end
end FiniteDrawing.FiniteZero.Thom.Rational
