import SolverPolyDegree

namespace FiniteDrawing.FiniteZero.Thom.Companion
open Finset
open scoped Classical
noncomputable section

def Integral (p : Poly) : Prop := ∀ j, ∃ z : ℤ, (z : ℝ) = p.coeff j

def coeff (p : Poly) (j : ℕ) : ℤ :=
  if h : ∃ z : ℤ, (z : ℝ) = p.coeff j then Classical.choose h else 0

def A (p : Poly) : ℤ := coeff p (natDegree p)

def shifted (p : Poly) (d j : ℕ) : ℤ :=
  if d - natDegree p ≤ j then coeff p (j - (d - natDegree p)) else 0

def C (p : Poly) (d e j : ℕ) : ℤ :=
  if e+1 < d then if j = e+1 then A p else 0
  else if e+1 = d then if j < d then -shifted p d j else 0 else 0

variable {p : Poly} {d e j : ℕ} {x : ℝ}

theorem Integral.cast (h : Integral p) (j : ℕ) : (coeff p j : ℝ) = p.coeff j := by
  rw [coeff,dite_eq_left (h j)]
  exact Classical.choose_spec (h j)

theorem Integral.leading (h : Integral p) : (A p : ℝ) = lc p := h.cast _

theorem A_ne (h : Integral p) (nz : p ≠ 0) : A p ≠ 0 := by
  intro z
  exact lc_ne nz (by rw [← h.leading,z,Int.cast_zero])

theorem shifted_sum (h : Integral p) (le : natDegree p ≤ d) (x : ℝ) :
    (∑ j ∈ range (d+1), (shifted p d j : ℝ) * x^j) = x^(d-natDegree p) * p.eval x := by
  rw [show d+1 = d-natDegree p + (natDegree p+1) by omega, sum_range_add]
  have low : (∑ j ∈ range (d-natDegree p), (shifted p d j : ℝ) * x^j) = 0 := by
    apply sum_eq_zero
    intro j hj
    simp [shifted,not_le.mpr (mem_range.mp hj)]
  rw [low,zero_add,eval_value (le_refl (natDegree p)),value,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [shifted,ite_eq_left (Nat.le_add_right _ _),Nat.add_sub_cancel_left,h.cast,pow_add]
  ring

theorem shifted_top (p : Poly) (le : natDegree p ≤ d) : shifted p d d = A p := by
  rw [shifted,ite_eq_left (Nat.sub_le _ _),Nat.sub_sub_self le,A]

theorem row (h : Integral p) (le : natDegree p ≤ d) (root : p.eval x = 0) (he : e < d) :
    (A p : ℝ) * x^e * x = ∑ j ∈ range d, (C p d e j : ℝ) * x^j := by
  rw [mul_assoc,← pow_succ]
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt he) with lt|eq
  · simp [C,lt,ite_mul]
  · change e+1 = d at eq
    have sum := shifted_sum h le x
    rw [root,mul_zero,sum_range_succ,shifted_top p le] at sum
    have e' : (∑ j ∈ range d, (C p d e j : ℝ) * x^j) =
        -(∑ j ∈ range d, (shifted p d j : ℝ) * x^j) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun j hj => by simp [C,eq,mem_range.mp hj]
    rw [e',eq]
    exact eq_neg_of_add_eq_zero_left (by rwa [add_comm])

theorem C_col (p : Poly) (d e j : ℕ) (h : d ≤ j) : C p d e j = 0 := by
  unfold C
  split_ifs <;> first | rfl | omega

theorem C_row (p : Poly) (d e j : ℕ) (h : d ≤ e) : C p d e j = 0 := by
  unfold C
  split_ifs <;> first | rfl | omega

variable {k : ℕ} {P : Fin k → Poly}

def B (P : Fin k → Poly) : ℤ := ∏ a, A (P a)
def others (P : Fin k → Poly) (i : Fin k) : ℤ := ∏ a, if a = i then 1 else A (P a)
def W (P : Fin k → Poly) (d : ℕ) (i : Fin k) (e j : ℕ) : ℤ :=
  others P i * C (P i) d e j

theorem B_ne (h : ∀ i, Integral (P i)) (nz : ∀ i, P i ≠ 0) : B P ≠ 0 :=
  prod_ne_zero_iff.mpr (fun i _ => A_ne (h i) (nz i))

theorem B_split (P : Fin k → Poly) (i : Fin k) : B P = others P i * A (P i) := by
  have e : others P i = ∏ a ∈ univ.erase i, A (P a) := by
    rw [others,← prod_erase_mul _ _ (mem_univ i),ite_eq_left rfl,mul_one]
    exact prod_congr rfl (fun a ha => ite_eq_right (mem_erase.mp ha).1)
  rw [e,prod_erase_mul _ _ (mem_univ i)]
  rfl

theorem scaled (i : Fin k) (h : Integral (P i)) (le : natDegree (P i) ≤ d)
    (root : (P i).eval x = 0) (he : e < d) :
    (B P : ℝ) * x^e * x = ∑ j ∈ range d, (W P d i e j : ℝ) * x^j := by
  rw [B_split P i,Int.cast_mul,mul_assoc,mul_assoc,← mul_assoc (A (P i) : ℝ),
    row h le root he,mul_sum]
  exact sum_congr rfl fun _ _ => by rw [W,Int.cast_mul,mul_assoc]

end
#print axioms row
#print axioms scaled
end FiniteDrawing.FiniteZero.Thom.Companion
