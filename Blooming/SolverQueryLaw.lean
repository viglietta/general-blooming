import SolverMomentFactor
import SolverIndexSpace
import SolverIndexLocal

namespace FiniteDrawing.FiniteZero.Thom
open Bridge.Workspace Complexity Finset
noncomputable section

def QueryLaw (I : Poly → Poly → ℤ) : Prop :=
  ∀ p w : Poly, p ≠ 0 → I p (derivative p * w) =
    ∑ a ∈ rootSet p, signed (w.eval a)

variable {X : Type} {s : X → Word} {P Q : X → Poly} {d D : X → ℕ}
    {I : Poly → Poly → ℤ}

theorem PolyAccess.moments (law : IndexLaws I) (query : QueryLaw I)
    (hp : PolyAccess s P) (hq : PolyAccess s Q)
    (hd : Short s d) (hD : Short s D)
    (dp : ∀ x, natDegree (P x) ≤ d x) (dq : ∀ x, natDegree (Q x) ≤ D x)
    (nz : ∀ x, P x ≠ 0) :
    RootMoments s d (fun x => (P x).coeff) (fun x a => signed ((Q x).eval a))
      (fun x => rootSet (P x)) := by
  intro Y u x n t ctx hn ht
  have p := hp.lift x ctx
  have q := hq.lift x ctx
  have a := hd.lift x ctx
  have b := hD.lift x ctx
  let F (y : Y) (i : ℕ) := factor (d (x y)) (P (x y)) (Q (x y)) (t y i)
  have family : PolyFamily u F := by
    intro Z v y i hy hi
    exact factor_space (a.lift y hy) (p.lift y hy) (q.lift y hy) (ht y hy hi)
  have drv : PolyAccess u (fun y => derivative (P (x y))) := p.derive (Short.const u 1)
  have product := drv.mul (family.prod (Short.ofUnary hn))
  have size := a.add ((Short.ofUnary hn).mul (a.add b))
  have run := p.index_space product size
    (fun y => (dp (x y)).trans (Nat.le_add_right _ _)) (fun y => by
      apply (degree_mul_le _ _).trans
      refine Nat.add_le_add ((derivative_bound (dp (x y))).trans (Nat.sub_le _ _)) ?_
      apply prod_degree
      exact fun i _ => (factor_degree _ _ _ _ (dp (x y))).trans
        (Nat.add_le_add_left (dq (x y)) _))
    (fun y => nz (x y)) law
  apply run.change
  intro y
  rw [query _ _ (nz (x y))]
  refine sum_congr rfl fun r _ => ?_
  rw [Polynomial.eval_prod,signed_prod]
  exact prod_congr rfl fun i _ => factor_sign (dp (x y)) _ _ _

#print axioms PolyAccess.moments
end
end FiniteDrawing.FiniteZero.Thom
