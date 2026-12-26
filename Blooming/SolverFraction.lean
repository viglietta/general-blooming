import SolverShortDiv
import SolverDigits

namespace Bridge.Workspace
open Complexity

theorem fraction_digit (r m w i : ℕ) (hr : r < m) :
    digit (r * 2^w / m) i =
    if w ≤ i then 0 else (r * (2^(w-i) % (m*2)) % (m*2)) / m := by
  unfold digit
  split
  · rename_i le
    have h : r*2^w / m < 2^i := by
      apply (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mpr
      rw [Nat.mul_comm (2^i)]
      exact Nat.mul_lt_mul_of_lt_of_le hr (Nat.pow_le_pow_right (by decide) le) (by positivity)
    rw [Nat.div_eq_of_lt h]
  · rename_i gt
    have e : r * 2^w = (r * 2^(w-i)) * 2^i := by
      rw [mul_assoc,← pow_add,Nat.sub_add_cancel (by omega : i ≤ w)]
    rw [Nat.div_div_eq_div_mul,Nat.mul_comm m (2^i),← Nat.div_div_eq_div_mul,
      e,Nat.mul_div_cancel _ (by positivity),Nat.mul_mod_mod,Nat.mod_mul_right_div_self]

variable {X : Type} {s : X → Word} {r m w : X → ℕ}

theorem Short.fraction (hr : Short s r) (hm : Short s m) (hw : Short s w)
    (lt : ∀ x, r x < m x) : Readable s (fun x => r x * 2^(w x) / m x) := by
  intro Y u x i hx hi
  have bw := hw.lift x hx
  have d := hm.lift x hx
  have b := d.mul (Short.const u 2)
  have exp := (Short.const u 2).powRem (bw.sub hi) b (fun y => by
    have := lt (x y)
    omega)
  apply (cond (bw.le_bit hi) (Short.const u 0)
    ((((hr.lift x hx).mul exp).rem b).div d)).change
  intro y
  simp only [fraction_digit _ _ _ _ (lt (x y)), decide_eq_true_eq]

#print axioms Short.fraction
end Bridge.Workspace
