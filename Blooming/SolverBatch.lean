import SolverStream
import SolverBoundedFold
import SolverBatchCarry

namespace Bridge.Workspace
open Complexity
variable {X : Type} {s : X → Word} {a n : X → ℕ}

theorem Readable.shift (ha : Readable s a) (hn : Short s n) :
    Readable s (fun x => a x * 2^(n x)) := by
  intro Y u x i h hi
  have h' := hn.lift x h
  apply (Short.cond (hi.lt_bit h') (Short.const u 0) (ha x h (hi.sub h'))).change
  intro y
  simp only [digit_shift,decide_eq_true_eq]

def Family (s : X → Word) (f : X → ℕ → ℕ) : Prop :=
  ∀ {Y : Type} {u : Y → Word} (x : Y → X) {j i : Y → ℕ},
    Space u (fun y => s (x y)) → Short u j → Short u i →
    Short u (fun y => digit (f (x y) (j y)) (i y))

variable {f : X → ℕ → ℕ}

theorem Family.columns (h : Family s f) (hn : Short s n) :
    Columns s (fun x => sumCol (f x) (n x)) := by
  intro Y u x i hx hi
  apply (hn.lift x hx).sumBits (fun y j => digit (f (x y) j) (i y))
  · intro Z t y j hy hj
    exact h (x ∘ y) (hx.lift y hy) hj (hi.lift y hy)
  · exact fun _ _ => digit_le _ _

theorem Family.sum (h : Family s f) (hn : Short s n) :
    Readable s (fun x => ∑ j ∈ Finset.range (n x), f x j) := by
  intro Y u x i hx hi
  let v (y : Y) := sumCol (f (x y)) (n (x y))
  have sc : Columns u v := by
    intro Z t y j hy hj
    exact h.columns hn (x ∘ y) (hx.lift y hy) hj
  have c : Short u (fun y => carry (v y) (i y)) := by
    apply hi.boundedFold (hn.lift x hx) (v:=fun y => carry (v y))
      (fun y j k => (k+v y j)/2) (Short.const u 0)
    · intro Z t y j k hy hj hk
      exact (hk.add (sc y hy hj)).half
    · exact fun _ _ => rfl
    · exact fun y _ _ => carry_le (fun _ _ => sumCol_le _ _ _)
  apply (c.add (sc id (Space.id u) hi)).mod.change
  intro y
  rw [digit_sum]
  rfl

#print axioms Readable.shift
#print axioms Family.sum
end Bridge.Workspace
