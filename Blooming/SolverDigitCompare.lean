import SolverDigits

namespace Bridge.Workspace
open Complexity

theorem borrow_step (a b k : ℕ) :
    (decide (a % 2^(k+1) < b % 2^(k+1))).toNat =
      (decide (digit a k < digit b k + (decide (a % 2^k < b % 2^k)).toNat)).toNat := by
  have ha := Nat.mod_lt a (Nat.two_pow_pos k)
  have hb := Nat.mod_lt b (Nat.two_pow_pos k)
  rw [pow_succ,Nat.mod_mul,Nat.mod_mul (x:=b)]
  change (decide (a % 2^k + 2^k * digit a k < b % 2^k + 2^k * digit b k)).toNat = _
  have da : digit a k = 0 ∨ digit a k = 1 := by have := digit_le a k; omega
  have db : digit b k = 0 ∨ digit b k = 1 := by have := digit_le b k; omega
  rcases da with da|da <;> rcases db with db|db <;>
    by_cases e : a % 2^k < b % 2^k <;> simp [da,db,e] <;> omega

namespace Readable
variable {X : Type} {s : X → Word} {a b n : X → ℕ}
    (ra : Readable s a) (rb : Readable s b) (hn : Short s n)
    (ha : ∀ x, a x < 2^(n x)) (hb : ∀ x, b x < 2^(n x))

include ra rb hn in
theorem borrow : Short s (fun x => (decide (a x % 2^(n x) < b x % 2^(n x))).toNat) := by
  apply hn.fold (v:=fun x k => (decide (a x % 2^k < b x % 2^k)).toNat)
    (fun x k c => (decide (digit (a x) k < digit (b x) k + c)).toNat)
  · exact (Short.const s 0).change fun _ => by simp [Nat.mod_one]
  · intro Y u x i k hu hi hk
    exact Short.of_bit ((ra x hu hi).lt_bit ((rb x hu hi).add hk))
  · exact fun _ _ => borrow_step _ _ _
  · intro x k _
    exact (Bool.toNat_le _).trans (by omega)

include ra rb hn ha hb

theorem lt_bit : Space s (fun x => [decide (a x < b x)]) := by
  apply (ra.borrow rb hn).as_bit.change
  intro x
  rw [Nat.mod_eq_of_lt (ha x),Nat.mod_eq_of_lt (hb x)]
  cases decide (a x < b x) <;> rfl

theorem eq_bit : Space s (fun x => [decide (a x = b x)]) := by
  have ab := Short.of_bit (ra.lt_bit rb hn ha hb)
  have ba := Short.of_bit (rb.lt_bit ra hn hb ha)
  apply (ab.add ba).zero_bit.change
  intro x
  rcases lt_trichotomy (a x) (b x) with h|h|h
  · simp [h,h.not_gt,h.ne]
  · simp [h]
  · simp [h,h.not_gt,h.ne']

#print axioms lt_bit
#print axioms eq_bit
end Readable
end Bridge.Workspace
