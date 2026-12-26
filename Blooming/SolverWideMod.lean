import SolverWide
import SolverShortDiv

namespace Bridge.Workspace.Wide
open Complexity

theorem sum_digit (a n : ℕ) :
    (∑ i ∈ Finset.range n, digit a i * 2^i) + a / 2^n * 2^n = a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    rw [digit_rec a n,Nat.add_mul,← Nat.add_assoc] at ih
    refine Eq.trans ?_ ih
    congr 1
    rw [pow_succ]
    ac_rfl

theorem rem {X : Type} {s : X → Word} {a m : X → ℕ} (ha : Wide s a) (hm : Short s m)
    (pos : ∀ x, 0 < m x) : Short s (fun x => a x % m x) := by
  obtain ⟨n,hn,bound⟩ := ha.2
  let v (x : X) (k : ℕ) := (∑ i ∈ Finset.range k, digit (a x) i * 2^i) % m x
  have res : Short s (fun x => v x (n x)) := by
    apply hn.boundedFold hm (v := v)
      (fun x i r => (r + digit (a x) i * (2^i % m x)) % m x)
    · exact (Short.const s 0).change fun _ => by simp [v]
    · intro Y u x i r hu hi hr
      have mod := hm.lift x hu
      have wt := (Short.const u 2).powRem hi mod (fun y => pos (x y))
      exact (hr.add ((ha.read x hu hi).mul wt)).rem mod
    · intro x i
      unfold v
      rw [Finset.sum_range_succ,Nat.add_mod,Nat.add_mod (_ % _) (_ * (_ % _)),Nat.mod_mod,Nat.mul_mod_mod]
    · exact fun x _ _ => (Nat.mod_lt _ (pos x)).le
  apply res.change
  intro x
  have exactSum := sum_digit (a x) (n x)
  rw [Nat.div_eq_of_lt (bound x),zero_mul,add_zero] at exactSum
  unfold v
  rw [exactSum]

#print axioms sum_digit
#print axioms rem
end Bridge.Workspace.Wide
