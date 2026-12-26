import SolverUnary
import SolverShortFactors
import SolverDigits
import SolverRadix

namespace Bridge.Workspace.Short
open Complexity
open Emit (ones)

variable {X : Type} {s : X → Word} {b k v i : X → ℕ}

theorem radixPow (hb : Short s b) (hk : Space s (fun x => ones (k x))) :
    Short s (fun x => b x ^ k x) := by
  obtain ⟨w,hw,e⟩ := hb
  have cap := two_pow (hw.unaryLength.unaryMul hk)
  have base : Short s b := ⟨w,hw,e⟩
  apply (base.powMin (ofUnary hk) cap).change
  intro x
  rw [Nat.pow_mul]
  exact min_eq_right (Nat.pow_le_pow_left ((e x) ▸ (counter_bound (w x)).le) _)

theorem radixTail (hb : Short s b) (hv : Short s v) (hi : Short s i) :
    Short s (fun x => v x / b x ^ i x) := by
  apply (hv.div (hb.powMin hi hv.succ)).change
  intro x
  rcases le_total (b x ^ i x) (v x + 1) with h|h
  · rw [min_eq_right h]
  · rw [min_eq_left h,Nat.div_eq_of_lt (Nat.lt_succ_self _),Nat.div_eq_of_lt (by omega)]

theorem radixGet (hb : Short s b) (hv : Short s v) (hi : Short s i) :
    Short s (fun x => Radix.get (b x) (v x) (i x)) :=
  (hb.radixTail hv hi).rem hb

theorem pack {p : X → ℕ → ℕ} (hb : Short s b) (hk : Space s (fun x => ones (k x)))
    (hp : Columns s p) (pos : ∀ x, 0 < b x) (bd : ∀ x i, i < k x → p x i < b x) :
    Short s (fun x => Radix.pack (b x) (k x) (p x)) := by
  have cap := hb.radixPow hk
  apply (ofUnary hk).boundedFoldOn cap (v := fun x j => Radix.pack (b x) j (p x))
    (fun x j a => a + p x j * min (b x ^ k x) (b x ^ j))
  · exact (const s 0).change fun _ => by simp [Radix.pack]
  · intro Y u x j a ctx hj ha
    have wt := (hb.lift x ctx).powMin hj (cap.lift x ctx)
    exact ha.add ((hp x ctx hj).mul wt)
  · intro x j hj
    rw [Radix.pack_succ,min_eq_right (Nat.pow_le_pow_right (pos x) hj.le)]
  · intro x j hj
    exact (Radix.pack_lt _ _ _ (pos x) (fun i hi => bd x i (hi.trans_le hj))).le.trans
      (Nat.pow_le_pow_right (pos x) hj)

#print axioms radixPow
#print axioms radixTail
#print axioms radixGet
#print axioms pack
end Bridge.Workspace.Short
