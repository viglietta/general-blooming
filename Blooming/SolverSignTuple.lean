import SolverSignTupleRoot
import SolverPolarFormula
import SolverBandValid
import SolverCompanionGuard

namespace FiniteDrawing.FiniteZero.Thom
open Bridge.Workspace Complexity
noncomputable section
open scoped Classical

def HasLabel (d : ℕ) (P : Poly) (i : ℕ) (a : ℝ) :=
  P.eval a = 0 ∧ label d P.coeff (modulus d P.coeff) a = i

theorem hasLabel_iff {d i : ℕ} {P : Poly} (dp : natDegree P ≤ d) (nz : P ≠ 0)
    (a : ℝ) : HasLabel d P i a ↔
      occupied d P.coeff (modulus d P.coeff) i ∧ a = rootAt d P.coeff i := by
  rw [HasLabel,eval_value dp]
  constructor
  · rintro ⟨r,e⟩
    exact ⟨⟨a,r,e⟩,(rootAt_eq (coeff_ne nz dp) r e).symm⟩
  · rintro ⟨occ,rfl⟩
    exact rootAt_spec occ

theorem UnaryTests.has_label {X : Type} {s : X → Word} {a : X → ℝ} {P : X → Poly}
    {d i : X → ℕ} (h : UnaryTests s a) (hp : PolyAccess s P) (hd : Short s d)
    (dp : ∀ x, natDegree (P x) ≤ d x) (nz : ∀ x, P x ≠ 0) (hi : Short s i) :
    Space s (fun x => [decide (HasLabel (d x) (P x) (i x) (a x))]) := by
  apply ((hp.root_occupied hd dp nz hi).andDecide (h.eq_root hp hd dp nz hi)).change
  intro x
  simp only [hasLabel_iff (dp x) (nz x)]

end
end FiniteDrawing.FiniteZero.Thom

namespace Bridge.Workspace
open Complexity FiniteDrawing.FiniteZero.Thom
open Emit (ones)
open scoped Classical
noncomputable section

variable {X : Type} {s : X → Word} {k M N a i : X → ℕ}

theorem Short.all_Fin (hk : Short s k) (p : ∀ x, Fin (k x) → Prop)
    (test : ∀ {Y : Type} {t : Y → Word} (x : Y → X) (j : ∀ y, Fin (k (x y))),
      Space t (fun y => s (x y)) → Short t (fun y => (j y).val) →
        Space t (fun y => [decide (p (x y) (j y))])) :
    Space s (fun x => [decide (∀ j, p x j)]) := by
  let bad (x : X) (j : ℕ) := if h : j < k x then ¬p x ⟨j,h⟩ else False
  have fail := hk.exists_lt bad (by
    intro Y t x j ctx hj
    let valid (y : Y) := j y < k (x y)
    let idx (y : Subtype valid) : Fin (k (x y.val)) := ⟨j y.val,y.property⟩
    have read := test (fun y : Subtype valid => x y.val) idx (ctx.pull Subtype.val)
      (hj.pull Subtype.val)
    apply (Space.whenTrue (p:=fun y => j y < k (x y)) (hj.lt_bit (hk.lift x ctx))
      read.notDecide).change
    intro y
    by_cases h : j y < k (x y) <;> simp [bad,h,idx])
  apply (Short.of_bit fail).zero_bit.change
  intro x
  have eq : (¬ ∃ j < k x, bad x j) ↔ ∀ j, p x j := by
    constructor
    · intro h j
      by_contra e
      exact h ⟨j.val,j.isLt,by simp [bad,j.isLt,e]⟩
    · rintro h ⟨j,hj,b⟩
      exact (show ¬p x ⟨j,hj⟩ by simpa only [bad,dite_eq_left hj] using b) (h _)
  by_cases b : ∃ j < k x, bad x j
  · have no : ¬∀ i, p x i := mt eq.mpr (not_not.mpr b)
    simp [b,no]
  · simp [b,eq.mp b]

namespace Polar
variable {c : X → Table}

theorem point_unary (hk : Space s (fun x => ones (k x))) (hm : Short s M)
    (hn : Short s N) (hc : Walk.Entries s c) (ha : Short s a) (hi : Short s i) :
    UnaryTests s (fun x => point (k x) (M x) (N x) (c x) (a x) (i x)) := by
  have hj : Short s (fun x => rootId (N x) (a x)) := ha.rem (width_space hn)
  have hr : Short s (fun x => orderId (N x) (a x)) := (ha.div (width_space hn)).rem hn.succ
  have hv : Short s (fun x => site (k x) (M x) (N x) (a x)) :=
    ((ha.div (width_space hn)).div hn.succ).rem ((hm.add hn).succ.radixPow hk)
  have hp := safe_space (poly_space hk hm hn hc hr hv) hn (fun _ => poly_degree _ _ _ _ _ _)
  have hd := poly_space hk hm hn hc hr.succ hv
  have num := numerator_space hk hm hn hc hr hv id (Space.id s) hi
  exact UnaryTests.ratio num hd hn (fun _ => numerator_degree _ _ _ _ _ _ _)
    (fun _ => poly_degree _ _ _ _ _ _) hp hn
    (fun _ => safe_degree (poly_degree _ _ _ _ _ _)) (fun _ => safe_nonzero _) hj

def AxisValues (s : X → Word) (j : ∀ x, Fin (k x) → ℕ) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃t : Y → Word⦄ (x : Y → X) (i : ∀ y, Fin (k (x y))),
    Space t (fun y => s (x y)) → Short t (fun y => (i y).val) →
      Short t (fun y => j (x y) (i y))

variable {P : ∀ x, Fin (k x) → Poly} {d j : ∀ x, Fin (k x) → ℕ}

theorem point_matches (hk : Space s (fun x => ones (k x))) (hm : Short s M)
    (hn : Short s N) (hc : Walk.Entries s c) (ha : Short s a)
    (hp : Companion.Family s P) (hd : AxisValues s d)
    (dp : ∀ x i, natDegree (P x i) ≤ d x i) (nz : ∀ x i, P x i ≠ 0)
    (hj : AxisValues s j) :
    Space s (fun x => [decide (∀ i : Fin (k x), HasLabel (d x i) (P x i) (j x i)
      (point (k x) (M x) (N x) (c x) (a x) i.val))]) := by
  apply (Short.ofUnary hk).all_Fin
  intro Y t x i ctx hi
  have e : Walk.Entries t (fun y => c (x y)) := by
    intro Z u y r b hy hr hb
    exact hc (x ∘ y) (ctx.lift y hy) hr hb
  have q : PolyAccess t (fun y => P (x y) (i y)) := by
    simpa [Companion.extend] using hp x ctx hi
  exact (point_unary (k:=fun y => k (x y)) (c:=fun y => c (x y))
    (hk.lift x ctx) (hm.lift x ctx) (hn.lift x ctx) e (ha.lift x ctx) hi).has_label
    q (hd x i ctx hi) (fun y => dp (x y) (i y)) (fun y => nz (x y) (i y)) (hj x i ctx hi)

#print axioms UnaryTests.has_label
#print axioms Short.all_Fin
#print axioms point_unary
#print axioms point_matches
end Polar
end
end Bridge.Workspace
