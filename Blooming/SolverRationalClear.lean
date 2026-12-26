import SolverRationalMath
import SolverSignedReal

namespace FiniteDrawing.FiniteZero.Thom.Rational
open LeanCanny LeanCanny.ETR Finset Bridge.Workspace Complexity
noncomputable section

def cleared {R : Type} [CommRing R] (t : Term) (w : ℕ → ℕ → ℤ)
    (z : ℕ → R) (d : R) : R :=
  ∑ j ∈ range (t.toData.size+1),
    (∑ u ∈ range (t.toData.size+1),
      t.eval (fun i => (u:R) * z i) * (Grid.coeff t.toData.size w j u : R)) *
    d^(2*t.toData.size-j)

theorem clear_value (t : Term) {w : ℕ → ℕ → ℤ} (hw : Grid.Moments t.toData.size w)
    (z : ℕ → ℝ) {d : ℝ} (hd : d ≠ 0) :
    cleared t w z d = (Grid.scale t.toData.size w : ℝ) *
      t.eval (fun i => z i / d) * d^(2*t.toData.size) := by
  have h : Bounded t.toData.size (fun a => t.eval (fun i => a * z i)) := by
    simpa only [Nat.mul_one] using Bounded.term (v:=fun i a => a * z i) t
      (fun i => Bounded.linear (z i))
  have e := h.interpolate hw d⁻¹
  simp only [inv_mul_eq_div] at e
  rw [← e,sum_mul]
  apply sum_congr rfl
  intro j hj
  have le := mem_range.mp hj
  rw [mul_assoc,inv_pow,inv_mul_eq_div]
  congr 1
  rw [eq_div_iff (pow_ne_zero j hd),← pow_add,Nat.sub_add_cancel (by omega)]

theorem clear_sign (t : Term) {w : ℕ → ℕ → ℤ} (hw : Grid.Moments t.toData.size w)
    (z : ℕ → ℝ) {d : ℝ} (hd : d ≠ 0) :
    signed (cleared t w z d) = signed (t.eval (fun i => z i / d)) := by
  have pos : 0 < d^(2*t.toData.size) := by
    rw [pow_mul]
    exact pow_pos (sq_pos_of_ne_zero hd) _
  rw [clear_value t hw z hd,signed_mul,signed_pos pos,mul_one,
    signed_mul,signed_pos (Grid.scale_real_pos hw),one_mul]

theorem eval_cast (t : Term) (z : ℕ → ℤ) :
    ((t.eval z : ℤ) : ℝ) = t.eval (fun i => (z i : ℝ)) := by
  induction t <;> simp_all [Term.eval]

theorem clear_cast (t : Term) (w : ℕ → ℕ → ℤ) (z : ℕ → ℤ) (d : ℤ) :
    ((cleared t w z d : ℤ) : ℝ) = cleared t w (fun i => (z i : ℝ)) (d : ℝ) := by
  simp only [cleared,Int.cast_sum,Int.cast_mul,eval_cast,Int.cast_natCast,Int.cast_pow,Int.cast_id]

def cap (t : Term) (M : ℕ) := t.toData.size*M + (2*t.toData.size)*M

theorem bounded_clear (t : Term) (w : ℕ → ℕ → ℤ) {M : ℕ} {z : ℕ → ℝ → ℝ}
    {d : ℝ → ℝ} (hz : ∀ i, Bounded M (z i)) (hd : Bounded M d) :
    Bounded (cap t M) (fun a => cleared t w (fun i => z i a) (d a)) := by
  let n := t.toData.size
  let vals (u : ℕ) (a : ℝ) := t.eval (fun i => (u:ℝ) * z i a)
  have h (u : ℕ) : Bounded (n*M) (vals u) := by
    apply Bounded.term (v:=fun i a => (u:ℝ) * z i a)
    intro i
    simpa only [zero_add] using (Bounded.const (u:ℝ)).mul (hz i)
  let row (j u : ℕ) (a : ℝ) := vals u a * (Grid.coeff n w j u : ℝ)
  have a (j : ℕ) : Bounded (n*M) (fun x => ∑ u ∈ range (n+1), row j u x) := by
    apply Bounded.sum (v:=row j)
    intro u
    simpa only [Nat.add_zero] using (h u).mul (Bounded.const (Grid.coeff n w j u : ℝ))
  let term (j : ℕ) (x : ℝ) := (∑ u ∈ range (n+1), row j u x) * d x ^ (2*n-j)
  apply Bounded.sum (v:=term)
  intro j
  exact (a j).mul ((hd.pow (2*n-j)).mono (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))

#print axioms clear_sign
#print axioms clear_cast
#print axioms bounded_clear
end
end FiniteDrawing.FiniteZero.Thom.Rational
