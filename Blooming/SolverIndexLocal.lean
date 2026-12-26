import SolverIndexFactor
import SolverSignedReal

namespace FiniteDrawing.FiniteZero.Thom
open Polynomial
open scoped Classical
noncomputable section

def turn (n : ℕ) (u : ℝ) : ℤ := if n%2 = 0 then 0 else signed u

def pole (p q : Poly) (x : ℝ) : ℤ :=
  if q = 0 then 0 else
    if (germ q x).ord < (germ p x).ord then
      turn ((germ p x).ord + (germ q x).ord) ((germ p x).unit * (germ q x).unit)
    else 0

variable {p q : Poly} {x u : ℝ} {n : ℕ}

theorem Factor.at_order (h : Factor p x n u) {k : ℕ} (le : k ≤ n) :
    ∃ v, Factor p x k v := by
  rcases le.eq_or_lt with rfl|lt
  · exact ⟨_,h⟩
  · exact ⟨_,h.lower lt⟩

theorem Factor.regular (h : Factor q x (germ p x).ord u) : pole p q x = 0 := by
  by_cases z : q = 0
  · simp [pole,z]
  have le := h.bound (germ q x).factor ((germ q x).regular z)
  simp [pole,z,not_lt.mpr le]

theorem Factor.pole_eq (h : Factor q x n u) (ne : u ≠ 0) (p : Poly) :
    pole p q x = if n < (germ p x).ord then
      turn ((germ p x).ord + n) ((germ p x).unit * u) else 0 := by
  rw [pole,ite_eq_right (h.nonzero ne),(h.germ_eq ne).1,(h.germ_eq ne).2]

theorem pole_off (hp : p ≠ 0) (hx : p.eval x ≠ 0) (q : Poly) : pole p q x = 0 := by
  have e := Nat.eq_zero_of_not_pos (mt (germ_root hp x).mp hx)
  simp [pole,e]

theorem pole_reduce (p q a : Poly) (x : ℝ) : pole p (q-a*p) x = pole p q x := by
  have factor : Factor (a*p) x (germ p x).ord (a.eval x * (germ p x).unit) := by
    simpa only [zero_add] using (Factor.simple a x).mul (germ p x).factor
  by_cases z : q = 0
  · subst q
    rw [((Factor.zero x _).sub factor).regular,(Factor.zero _ _).regular]
  rcases lt_or_ge (germ q x).ord (germ p x).ord with lt|le
  · have same := (germ q x).factor.sub (factor.lower lt)
    rw [sub_zero] at same
    exact (same.pole_eq ((germ q x).regular z) p).trans
      ((germ q x).factor.pole_eq ((germ q x).regular z) p).symm
  · obtain ⟨_,k⟩ := (germ q x).factor.at_order le
    rw [(k.sub factor).regular,k.regular]

theorem pole_neg (p q : Poly) (x : ℝ) : pole p (-q) x = -pole p q x := by
  by_cases z : q = 0
  · simp [z,pole]
  have h := (germ q x).regular z
  rw [(germ q x).factor.neg.pole_eq (neg_ne_zero.mpr h),(germ q x).factor.pole_eq h]
  simp [turn,mul_neg,signed_neg]
  split_ifs <;> simp

theorem pole_swap (hp : p ≠ 0) (hq : q ≠ 0) (x : ℝ) :
    pole p q x + pole q p x =
      turn ((germ p x).ord + (germ q x).ord) ((germ p x).unit * (germ q x).unit) := by
  simp only [pole,ite_eq_right hp,ite_eq_right hq]
  rw [Nat.add_comm (germ q x).ord,mul_comm (germ q x).unit]
  rcases lt_trichotomy (germ q x).ord (germ p x).ord with l|e|l
  · simp [l,not_lt.mpr l.le]
  · simp [turn,e,show ((germ p x).ord + (germ p x).ord)%2 = 0 by omega]
  · simp [l,not_lt.mpr l.le]

theorem finite_roots (hp : p ≠ 0) : {x | p.eval x = 0}.Finite ∧
    {x | p.eval x = 0}.ncard ≤ natDegree p := by
  simp_rw [eval_value (le_refl (natDegree p))]
  exact root_count ⟨_,le_rfl,lc_ne hp⟩

def rootSet (p : Poly) : Finset ℝ :=
  if hp : p ≠ 0 then (finite_roots hp).1.toFinset else ∅

theorem mem_rootSet (hp : p ≠ 0) (x : ℝ) : x ∈ rootSet p ↔ p.eval x = 0 := by
  simp [rootSet,hp]

theorem card_rootSet (p : Poly) : (rootSet p).card ≤ natDegree p := by
  by_cases hp : p = 0
  · simp [rootSet,hp]
  have e : (rootSet p : Set ℝ) = {x | p.eval x = 0} := Set.ext (mem_rootSet hp)
  rw [← Set.ncard_coe_finset,e]
  exact (finite_roots hp).2

def index (p q : Poly) : ℤ := ∑ x ∈ rootSet p, pole p q x

theorem index_zero (p : Poly) : index p 0 = 0 := by simp [index,pole]

theorem index_reduce (p q a : Poly) : index p (q-a*p) = index p q := by
  simp only [index,pole_reduce]

theorem index_neg (p q : Poly) : index p (-q) = -index p q := by
  simp only [index,pole_neg,Finset.sum_neg_distrib]

theorem index_enlarge (hp : p ≠ 0) (q : Poly) {s : Finset ℝ} (h : rootSet p ⊆ s) :
    index p q = ∑ x ∈ s, pole p q x :=
  Finset.sum_subset h (fun x _ e => pole_off hp (mt (mem_rootSet hp x).mpr e) q)

end
#print axioms pole_reduce
#print axioms pole_swap
#print axioms index_reduce
end FiniteDrawing.FiniteZero.Thom
