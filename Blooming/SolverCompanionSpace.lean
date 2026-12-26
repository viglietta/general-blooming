import SolverCompanion
import SolverPolyProduct
import SolverWalkProduct

namespace FiniteDrawing.FiniteZero.Thom
open Bridge.Workspace Complexity Finset
noncomputable section

variable {X : Type} {s : X → Word} {p : X → Poly} {d e j k : X → ℕ}

theorem PolyAccess.integral (h : PolyAccess s p) (x : X) : Companion.Integral (p x) := by
  obtain ⟨f,_,eq⟩ := h
  exact fun i => ⟨_,eq x i⟩

theorem PolyAccess.intCoeff (h : PolyAccess s p) (hj : Short s j) :
    ExactInt s (fun x => Companion.coeff (p x) (j x)) := by
  have integ := h.integral
  obtain ⟨f,hf,eq⟩ := h
  apply (IntFamily.get hf hj).change
  exact fun x => Int.cast_injective ((eq x _).trans ((integ x).cast _).symm)

namespace Companion

theorem A_space (hp : PolyAccess s p) (hd : Short s d)
    (bound : ∀ x, natDegree (p x) ≤ d x) :
    ExactInt s (fun x => A (p x)) :=
  hp.intCoeff (hp.degree hd bound)

theorem C_space (hp : PolyAccess s p) (hd : Short s d)
    (bound : ∀ x, natDegree (p x) ≤ d x) (he : Short s e) (hj : Short s j) :
    ExactInt s (fun x => C (p x) (d x) (e x) (j x)) := by
  have hm := hd.sub (hp.degree hd bound)
  have zero := ExactInt.const s 0
  have shift := ExactInt.cond (hm.le_bit hj) (hp.intCoeff (hj.sub hm)) zero
  have low := ExactInt.cond (hj.eq_bit he.succ) (A_space hp hd bound) zero
  have high := ExactInt.cond (hj.lt_bit hd) shift.neg zero
  apply (ExactInt.cond (he.succ.lt_bit hd) low (ExactInt.cond (he.succ.eq_bit hd) high zero)).change
  intro x
  simp [C,shifted]

def extend {m : ℕ} (P : Fin m → Poly) (i : ℕ) : Poly :=
  if h : i < m then P ⟨i,h⟩ else 1

def Family (s : X → Word) (P : ∀ x, Fin (k x) → Poly) : Prop :=
  PolyFamily s (fun x => extend (P x))

variable {P : ∀ x, Fin (k x) → Poly}

theorem Family.get (h : Family s P) (i : ∀ x, Fin (k x))
    (hi : Short s (fun x => (i x).val)) : PolyAccess s (fun x => P x (i x)) := by
  have b : PolyAccess s (fun x => extend (P x) (i x).val) := h id (Space.id s) hi
  simpa [extend] using b

theorem Family.integral (h : Family s P) (x : X) (i : Fin (k x)) : Integral (P x i) := by
  have b : PolyAccess s (fun y => extend (P y) i.val) := h id (Space.id s) (Short.const s i.val)
  simpa [extend] using PolyAccess.integral b x

theorem degree_extend {m n : ℕ} {Q : Fin m → Poly} (bound : ∀ i, natDegree (Q i) ≤ n)
    (i : ℕ) : natDegree (extend Q i) ≤ n := by
  unfold extend
  split
  · exact bound _
  · apply degree_le_iff.mpr
    intro j hj
    simp [Polynomial.coeff_one,show j ≠ 0 by omega]

theorem Family.leading (h : Family s P) (hd : Short s d)
    (bound : ∀ x i, natDegree (P x i) ≤ d x) :
    IntFamily s (fun x i => A (extend (P x) i)) := by
  intro Y u x i ctx hi
  exact A_space (h x ctx hi) (hd.lift x ctx) (fun y => degree_extend (bound (x y)) (i y))

theorem B_space (h : Family s P) (hk : Short s k) (hd : Short s d)
    (bound : ∀ x i, natDegree (P x i) ≤ d x) : ExactInt s (fun x => B (P x)) := by
  apply (IntFamily.prod (f:=fun x i => A (extend (P x) i)) (h.leading hd bound) hk).change
  intro x
  rw [← Fin.prod_univ_eq_prod_range]
  simp [B,extend]

theorem others_space (h : Family s P) (hk : Short s k) (hd : Short s d)
    (bound : ∀ x i, natDegree (P x i) ≤ d x) (i : ∀ x, Fin (k x))
    (hi : Short s (fun x => (i x).val)) : ExactInt s (fun x => others (P x) (i x)) := by
  have family : IntFamily s (fun x a => if a = (i x).val then 1 else A (extend (P x) a)) := by
    intro Y u x a ctx ha
    apply (ExactInt.cond (ha.eq_bit (hi.lift x ctx)) (ExactInt.const u 1)
      (h.leading hd bound x ctx ha)).change
    intro y
    simp
  apply (IntFamily.prod (f:=fun x a => if a = (i x).val then 1 else A (extend (P x) a))
    family hk).change
  intro x
  rw [← Fin.prod_univ_eq_prod_range]
  simp [others,extend,Fin.ext_iff]

theorem W_space (h : Family s P) (hk : Short s k) (hd : Short s d)
    (bound : ∀ x i, natDegree (P x i) ≤ d x) (i : ∀ x, Fin (k x))
    (hi : Short s (fun x => (i x).val)) (he : Short s e) (hj : Short s j) :
    ExactInt s (fun x => W (P x) (d x) (i x) (e x) (j x)) :=
  (others_space h hk hd bound i hi).mul (C_space (h.get i hi) hd (fun x => bound x _) he hj)

end Companion
end
#print axioms Companion.C_space
#print axioms Companion.B_space
#print axioms Companion.W_space
end FiniteDrawing.FiniteZero.Thom
