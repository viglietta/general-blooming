import SolverIndexInfinity
import SolverIndexDerivative
import SolverIndexSum

namespace FiniteDrawing.FiniteZero.Thom
open Polynomial
noncomputable section

theorem index_swap {p q : Poly} (hp : p ≠ 0) (hq : q ≠ 0) :
    index p q + index q p = jump p q := by
  have nz := product_ne hp hq
  have lp : rootSet p ⊆ rootSet (p*q) := by
    intro x hx
    rw [mem_rootSet nz,eval_mul,(mem_rootSet hp x).mp hx,zero_mul]
  have lq : rootSet q ⊆ rootSet (p*q) := by
    intro x hx
    rw [mem_rootSet nz,eval_mul,(mem_rootSet hq x).mp hx,mul_zero]
  rw [index_enlarge hp q lp,index_enlarge hq p lq,← Finset.sum_add_distrib]
  have total : (∑ x ∈ rootSet (p*q), (pole p q x + pole q p x)) =
      turn (natDegree (p*q)) (lc (p*q)) := by
    apply total_turn nz
    intro x _
    exact ⟨_,_,(germ p x).factor.mul (germ q x).factor,
      mul_ne_zero ((germ p x).regular hp) ((germ q x).regular hq),pole_swap hp hq x⟩
  rw [total,degree_product hp hq,leading_product hp hq]
  rfl

theorem index_step (p q a : Poly) (hp : p ≠ 0) (hq : q ≠ 0) :
    index p q = jump p q + index q (a*q-p) := by
  rw [← neg_sub p,index_neg,index_reduce]
  have e := index_swap hp hq
  omega

theorem index_laws : IndexLaws index :=
  ⟨fun p _ => index_zero p,fun p q a _ => index_reduce p q a,index_step⟩

theorem sturm_tarski {p : Poly} (hp : p ≠ 0) (w : Poly) {S V : ℕ → Poly}
    (pick : ∀ t < natDegree p, Pick p (derivative p * w) t (S t) (V t)) :
    (∑ x ∈ rootSet p, signed (w.eval x)) =
      ∑ t ∈ Finset.range (natDegree p), contribution p (derivative p * w) t (S t) (V t) :=
  (index_derivative p w).symm.trans (index_sum index_laws hp pick)

end
#print axioms index_laws
#print axioms sturm_tarski
end FiniteDrawing.FiniteZero.Thom
