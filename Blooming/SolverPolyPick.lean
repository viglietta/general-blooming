import SolverPolyMatrix
import SolverPolyContribution

namespace FiniteDrawing.FiniteZero.Thom
open Complexity Bridge.Workspace Finset
open scoped Classical
variable {X : Type} {s : X → Word} {P Q : X → Poly} {D t : X → ℕ}

theorem PolyAccess.pick (hp : PolyAccess s P) (hq : PolyAccess s Q) (hd : Short s D)
    (ht : Short s t) (dp : ∀ x, natDegree (P x) ≤ D x) (dq : ∀ x, natDegree (Q x) ≤ D x) :
    ∃ S V : X → Poly, PolyAccess s S ∧ PolyAccess s V ∧ ∀ x,
      Pick (P x) (Q x) (t x) (S x) (V x) := by
  obtain ⟨S,V,hs,hv,ok⟩ := hp.witness hq hd ht ht ht dp dq
  refine ⟨S,V,hs,hv,fun x => ⟨(ok x).1,?_⟩⟩
  rintro ⟨R,W,a,ne⟩
  exact (ok x).2.2.mpr ⟨R,W,a,a.2.1,ne⟩

private def Low (P Q : Poly) (t b : ℕ) : Prop :=
  ∃ S V, Admissible P Q t S V ∧ natDegree S ≤ t-1 ∧ S.coeff b ≠ 0

private theorem skipped_iff (P Q : Poly) (t : ℕ) :
    Skipped P Q t ↔ ∃ b < t, Low P Q t b := by
  constructor
  · rintro ⟨S,V,a,ne,lt⟩
    exact ⟨natDegree S,lt,S,V,a,by omega,lc_ne ne⟩
  · rintro ⟨b,hb,S,V,a,h,ne⟩
    exact ⟨S,V,a,by rintro rfl; simp at ne,by omega⟩

theorem PolyAccess.skipped (hp : PolyAccess s P) (hq : PolyAccess s Q) (hd : Short s D)
    (ht : Short s t) (dp : ∀ x, natDegree (P x) ≤ D x) (dq : ∀ x, natDegree (Q x) ≤ D x) :
    Space s (fun x => [decide (Skipped (P x) (Q x) (t x))]) := by
  let a (x : X) (j : ℕ) : ℤ := if Low (P x) (Q x) (t x) j then 1 else 0
  have read : IntFamily s a := by
    intro Y u x b ctx hb
    have h := ht.lift x ctx
    obtain ⟨S,V,⟨c,hc,ec⟩,_,ok⟩ := (hp.lift x ctx).witness (hq.lift x ctx)
      (hd.lift x ctx) h (h.sub (Short.const u 1)) hb (fun y => dp (x y)) (fun y => dq (x y))
    apply (ExactInt.cond ((IntFamily.get hc hb).eq_bit (ExactInt.const u 0))
      (ExactInt.const u 0) (ExactInt.const u 1)).change
    intro y
    have e : Low (P (x y)) (Q (x y)) (t (x y)) (b y) ↔ c y (b y) ≠ 0 := by
      unfold Low
      rw [← (ok y).2.2,← ec,ne_eq,Int.cast_eq_zero]
    by_cases z : c y (b y) = 0 <;> simp [a,e,z]
  apply ((ExactInt.const s 0).lt_bit (read.sum ht)).change
  intro x
  simp only [List.cons.injEq,and_true]
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq,skipped_iff]
  constructor
  · intro pos
    by_contra! none
    have e : (∑ j ∈ range (t x), a x j) = 0 :=
      sum_eq_zero fun j hj => ite_eq_right (none j (mem_range.mp hj))
    exact pos.ne' e
  · rintro ⟨j,hj,e⟩
    have nn (k) : 0 ≤ a x k := by unfold a; split <;> decide
    have pos : 0 < a x j := by simp [a,e]
    exact pos.trans_le (single_le_sum (fun k _ => nn k) (mem_range.mpr hj))

#print axioms PolyAccess.pick
#print axioms PolyAccess.skipped
end FiniteDrawing.FiniteZero.Thom
