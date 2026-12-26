import SolverDigits

namespace Bridge.Workspace
open Complexity
variable {X : Type} {s : X → Word} {a b n : X → ℕ}

theorem Columns.readable {v : X → ℕ → ℕ} (h : Columns s v)
    (size : ∀ x k, v x k ≤ k+2) (eq : ∀ x k, digit (a x) k = outBit (v x) k) : Readable s a := by
  intro Y u x i hu hi
  have lift : Columns u (fun y => v (x y)) := by
    intro Z t z j hz hj
    exact h (fun w => x (z w)) (hu.lift z hz) hj
  exact (lift.output (fun y => size (x y)) hi).change fun _ => (eq _ _).symm

theorem Readable.add (ha : Readable s a) (hb : Readable s b) :
    Readable s (fun x => a x + b x) := by
  refine Columns.readable (s:=s) (a:=fun x => a x + b x) (v:=fun x => addCol (a x) (b x)) ?_
    (fun x k => (addCol_le _ _ _).trans (by omega)) (fun _ _ => digit_add _ _ _)
  intro Y u x i hu hi
  exact (ha x hu hi).add (hb x hu hi)

theorem Short.sumBits (hn : Short s n) (f : X → ℕ → ℕ)
    (h : Columns s f) (bd : ∀ x k, f x k ≤ 1) :
    Short s (fun x => ∑ j ∈ Finset.range (n x), f x j) := by
  let v (x : X) (k : ℕ) := ∑ j ∈ Finset.range k, f x j
  apply hn.fold (v:=v) (fun x i t => t + f x i)
  · exact (Short.const s 0).change fun x => by simp [v]
  · intro Y u x i k hu hi hk
    exact hk.add (h x hu hi)
  · exact fun x k => Finset.sum_range_succ _ _
  · intro x k hk
    calc
      v x k ≤ ∑ _j ∈ Finset.range k, (1 : ℕ) :=
        Finset.sum_le_sum fun _ _ => bd _ _
      _ ≤ n x + 2 := by simp; omega

theorem Readable.partialProducts (ha : Readable s a) (hb : Readable s b)
    (hn : Short s n) : Short s (fun x => mulCol (a x) (b x) (n x)) := by
  apply hn.succ.sumBits (fun x j => digit (a x) j * digit (b x) (n x - j))
  · intro Y u x i hu hi
    exact (ha x hu hi).mul (hb x hu ((hn.lift x hu).sub hi))
  · intro x k
    exact Nat.mul_le_mul (digit_le _ _) (digit_le _ _)

theorem Readable.mul (ha : Readable s a) (hb : Readable s b) :
    Readable s (fun x => a x * b x) := by
  refine Columns.readable (s:=s) (a:=fun x => a x * b x) (v:=fun x => mulCol (a x) (b x)) ?_
    (fun x k => (mulCol_le _ _ _).trans (by omega)) (fun _ _ => digit_mul _ _ _)
  intro Y u x i hu hi
  exact Readable.partialProducts (s:=u) (a:=a ∘ x) (b:=b ∘ x) (ha.lift x hu) (hb.lift x hu) hi

#print axioms Readable.add
#print axioms Short.sumBits
#print axioms Readable.mul
end Bridge.Workspace
