import SolverBandChoiceDefs

namespace FiniteDrawing.FiniteZero.Thom
open Complexity Bridge.Workspace
open scoped Classical
noncomputable section

variable {X : Type} {s : X → Word} {p q : X → Poly} {d e i : X → ℕ}
  {a b : X → ℝ}

theorem PolyAccess.cross_signs (hp : PolyAccess s p) (hq : PolyAccess s q)
    (hd : Short s d) (he : Short s e) (dp : ∀ x, natDegree (p x) ≤ d x)
    (dq : ∀ x, natDegree (q x) ≤ e x) (nz : ∀ x, p x ≠ 0) (hi : Short s i) :
    IntFamily s (fun x => signs (e x) (q x).coeff (rootAt (d x) (p x).coeff (i x))) := by
  intro Y u x k ctx hk
  apply ((hp.lift x ctx).read_root ((hq.lift x ctx).derive hk) (hd.lift x ctx) (he.lift x ctx)
    (fun y => dp (x y)) (fun y => (iterated_bound _ _).trans (dq (x y)))
    (fun y => nz (x y)) (hi.lift x ctx)).change
  intro y
  exact congrArg signed (eval_jet (dq (x y)) (k y) _)

theorem root_or_default {p : Poly} {d : ℕ} (dp : natDegree p ≤ d) (i : ℕ) :
    p.eval (rootAt d p.coeff i) = 0 ∨ rootAt d p.coeff i = 0 := by
  by_cases h : occupied d p.coeff (modulus d p.coeff) i
  · exact .inl ((eval_value dp _).trans (rootAt_spec h).1)
  · exact .inr (dite_eq_right h)

theorem signs_lt (hd : Short s d) (dp : ∀ x, natDegree (p x) ≤ d x)
    (nz : ∀ x, p x ≠ 0) (va : ∀ x, (p x).eval (a x) = 0 ∨ a x = 0)
    (vb : ∀ x, (p x).eval (b x) = 0 ∨ b x = 0)
    (ha : IntFamily s (fun x => signs (d x) (p x).coeff (a x)))
    (hb : IntFamily s (fun x => signs (d x) (p x).coeff (b x))) :
    Space s (fun x => [decide (a x < b x)]) := by
  let δ := fun x k => signs (d x) (p x).coeff (a x) k - signs (d x) (p x).coeff (b x) k
  have diff : IntFamily s δ := by
    intro Y u x k ctx hk
    exact (ha x ctx hk).sub (hb x ctx hk)
  have last := IntFamily.last (d:=δ) diff hd
  apply ((ha id (Space.id s) last.succ).mul (diff id (Space.id s) last)).sign.change
  intro x
  have ord := order_with_zero (coeff_ne (nz x) (dp x))
    (x:=a x) (y:=b x) (by rw [← eval_value (dp x)]; exact va x)
    (by rw [← eval_value (dp x)]; exact vb x)
  simp only [List.cons.injEq,and_true,decide_eq_decide,ord,difference_test]
  rfl

#print axioms signs_lt

end
end FiniteDrawing.FiniteZero.Thom
