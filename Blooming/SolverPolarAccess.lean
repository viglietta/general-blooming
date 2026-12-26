import SolverPolarDefs
import SolverPolyInputs
import SolverPolyProduct
import SolverRewriteSpace

namespace Bridge.Workspace.Polar
open Finset Rewrite
open FiniteDrawing.FiniteZero Thom
noncomputable section

open Complexity
open Bridge.Emit (ones)

def integralRow (k M D v : ℕ) (c : Table) (b : ℕ) : ℤ :=
  ∑ u ∈ range ((M+1)^k), c u b * ∏ j ∈ range k, (digits D v j : ℤ) ^ digits M u j

def integralNeg (k M D v : ℕ) (c : Table) (i b : ℕ) : ℤ :=
  -(∑ u ∈ range ((M+1)^k), c u b * (digits M u i : ℤ) *
    ∏ j ∈ range k, (digits D v j : ℤ) ^ (digits M u j - (if j = i then 1 else 0)))

def poly (k M N : ℕ) (c : Table) (r v : ℕ) : Poly :=
  fromCoeffs (N-r) (intDiff (integralRow k M (M+N) v c) r)

def numerator (k M N : ℕ) (c : Table) (r v i : ℕ) : Poly :=
  fromCoeffs (N-r) (intDiff (integralNeg k M (M+N) v c i) r)

theorem poly_eval (k M N : ℕ) (c : Table) (r v : ℕ) (y : ℝ) :
    (poly k M N c r v).eval y = H k M N c r (grid (M+N) v) y := by
  rw [poly,fromCoeffs_value,← jet_integer,H]
  unfold row
  simp only [integralRow,grid,Int.cast_sum,Int.cast_mul,Int.cast_prod,
    Int.cast_pow,Int.cast_natCast]

theorem numerator_eval (k M N : ℕ) (c : Table) (r v i : ℕ) (y : ℝ) :
    (numerator k M N c r v i).eval y = -(dH k M N c r (grid (M+N) v) i y) := by
  rw [numerator,fromCoeffs_value,← jet_integer,dH]
  simp only [jet,Thom.value,iterate_diff,integralNeg,partialRow,grid,Int.cast_sum,
    Int.cast_mul,Int.cast_prod,Int.cast_pow,Int.cast_natCast,Int.cast_neg,neg_mul,sum_neg_distrib]

theorem poly_degree (k M N : ℕ) (c : Table) (r v : ℕ) :
    natDegree (poly k M N c r v) ≤ N :=
  (fromCoeffs_degree _ _).trans (Nat.sub_le _ _)

theorem numerator_degree (k M N : ℕ) (c : Table) (r v i : ℕ) :
    natDegree (numerator k M N c r v i) ≤ N :=
  (fromCoeffs_degree _ _).trans (Nat.sub_le _ _)

variable {X : Type} {s : X → Word} {k M D N v r i : X → ℕ} {c : X → Table}

theorem integralRow_space (hk : Space s (fun x => ones (k x))) (hm : Short s M)
    (hd : Short s D) (hv : Short s v) (hc : Walk.Entries s c) :
    IntFamily s (fun x => integralRow (k x) (M x) (D x) (v x) (c x)) := by
  intro Y u x b hx hb
  have terms : IntFamily u (fun y a => c (x y) a (b y) *
      ∏ j ∈ range (k (x y)), (digits (D (x y)) (v (x y)) j : ℤ) ^ digits (M (x y)) a j) := by
    intro Z t y a hy ha
    have h := hx.lift y hy
    have factors : IntFamily t (fun z j =>
        (digits (D (x (y z))) (v (x (y z))) j : ℤ) ^ digits (M (x (y z))) (a z) j) := by
      intro W p z j hz hj
      have q := h.lift z hz
      exact (digits_space (hd.lift ((x ∘ y) ∘ z) q) (hv.lift ((x ∘ y) ∘ z) q) hj).exactInt.pow
        (digits_space (hm.lift ((x ∘ y) ∘ z) q) (ha.lift z hz) hj)
    exact (hc (x ∘ y) h ha (hb.lift y hy)).mul (factors.prod ((Short.ofUnary hk).lift (x ∘ y) h))
  exact terms.sum ((hm.succ.radixPow hk).lift x hx)

theorem integralNeg_space (hk : Space s (fun x => ones (k x))) (hm : Short s M)
    (hd : Short s D) (hv : Short s v) (hc : Walk.Entries s c) (hi : Short s i) :
    IntFamily s (fun x => integralNeg (k x) (M x) (D x) (v x) (c x) (i x)) := by
  intro Y u x b hx hb
  have terms : IntFamily u (fun y a => c (x y) a (b y) * (digits (M (x y)) a (i (x y)) : ℤ) *
      ∏ j ∈ range (k (x y)), (digits (D (x y)) (v (x y)) j : ℤ) ^
        (digits (M (x y)) a j - (if j = i (x y) then 1 else 0))) := by
    intro Z t y a hy ha
    have h := hx.lift y hy
    have factors : IntFamily t (fun z j => (digits (D (x (y z))) (v (x (y z))) j : ℤ) ^
        (digits (M (x (y z))) (a z) j - (if j = i (x (y z)) then 1 else 0))) := by
      intro W p z j hz hj
      have q := h.lift z hz
      have sub : Short p (fun w => if j w = i (x (y (z w))) then 1 else 0) := by
        apply (Short.cond (hj.eq_bit (hi.lift ((x ∘ y) ∘ z) q))
          (Short.const p 1) (Short.const p 0)).change
        intro w
        simp
      exact (digits_space (hd.lift ((x ∘ y) ∘ z) q) (hv.lift ((x ∘ y) ∘ z) q) hj).exactInt.pow
        ((digits_space (hm.lift ((x ∘ y) ∘ z) q) (ha.lift z hz) hj).sub sub)
    have factor := digits_space (hm.lift (x ∘ y) h) ha (hi.lift (x ∘ y) h)
    exact ((hc (x ∘ y) h ha (hb.lift y hy)).mul factor.exactInt).mul
      (factors.prod ((Short.ofUnary hk).lift (x ∘ y) h))
  exact (terms.sum ((hm.succ.radixPow hk).lift x hx)).neg

theorem poly_space (hk : Space s (fun x => ones (k x))) (hm : Short s M)
    (hn : Short s N) (hc : Walk.Entries s c) (hr : Short s r) (hv : Short s v) :
    PolyAccess s (fun x => poly (k x) (M x) (N x) (c x) (r x) (v x)) := by
  have a : IntFamily s (fun x => integralRow (k x) (M x) (M x+N x) (v x) (c x)) :=
    integralRow_space hk hm (hm.add hn) hv hc
  exact PolyAccess.ofCoeffs (hn.sub hr) (a.iteratedDerivative hr)

theorem numerator_space (hk : Space s (fun x => ones (k x))) (hm : Short s M)
    (hn : Short s N) (hc : Walk.Entries s c) (hr : Short s r) (hv : Short s v) :
    PolyFamily s (fun x => numerator (k x) (M x) (N x) (c x) (r x) (v x)) := by
  intro Y u x i hx hi
  have e : Walk.Entries u (fun y => c (x y)) := by
    intro Z t y a b hy ha hb
    exact hc (x ∘ y) (hx.lift y hy) ha hb
  have a : IntFamily u (fun y => integralNeg (k (x y)) (M (x y)) (M (x y) + N (x y))
      (v (x y)) (c (x y)) (i y)) := integralNeg_space (k:=fun y => k (x y)) (c:=fun y => c (x y)) (hk.lift x hx)
    (hm.lift x hx) ((hm.add hn).lift x hx) (hv.lift x hx) e hi
  exact PolyAccess.ofCoeffs ((hn.sub hr).lift x hx) (a.iteratedDerivative (hr.lift x hx))

#print axioms poly_eval
#print axioms numerator_eval
#print axioms poly_space
#print axioms numerator_space

end
end Bridge.Workspace.Polar
