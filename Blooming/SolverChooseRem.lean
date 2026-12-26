import SolverChooseFactors
import SolverShortFactors
import SolverShortDiv

namespace Bridge.Workspace
open Complexity Finset
variable {X : Type} {s : X → Word} {n i p m : X → ℕ}

theorem Short.factorialExp (hn : Short s n) (hp : Short s p) :
    Short s (fun x => factExp (n x) (p x)) := by
  apply hn.boundedFold (hn.mul hn) (v:=fun x k => factExp k (p x))
    (fun x k a => a + (k+1).factorization (p x))
  · exact (Short.const s 0).change fun _ => by simp [factExp]
  · intro Y u x k a ctx hk ha
    exact ha.add (hk.succ.factorization (hp.lift x ctx))
  · exact fun _ _ => sum_range_succ _ _
  · intro x k hk
    rw [← pow_two]
    exact (factExp_sq _ _).trans (Nat.pow_le_pow_left hk 2)

theorem Short.prodRem (hn : Short s n) (hm : Short s m) (pos : ∀ x, 0 < m x)
    (f : X → ℕ → ℕ)
    (hf : ∀ {Y : Type} {u : Y → Word} (x : Y → X) {j : Y → ℕ},
      Space u (fun y => s (x y)) → Short u j →
      Short u (fun y => f (x y) (j y) % m (x y))) :
    Short s (fun x => (∏ j ∈ range (n x), f x j) % m x) := by
  apply hn.boundedFold hm (v:=fun x k => (∏ j ∈ range k, f x j) % m x)
    (fun x k a => a * (f x k % m x) % m x)
  · exact ((Short.const s 1).rem hm).change fun _ => by simp
  · intro Y u x k a ctx hk ha
    exact (ha.mul (hf x ctx hk)).rem (hm.lift x ctx)
  · intro x k
    rw [prod_range_succ,Nat.mul_mod]
  · exact fun x _ _ => (Nat.mod_lt _ (pos x)).le

theorem Short.chooseRem (hn : Short s n) (hi : Short s i) (hm : Short s m)
    (pos : ∀ x, 0 < m x) :
    Short s (fun x => (n x).choose (i x) % m x) := by
  let f (x : X) (p : ℕ) :=
    p^(factExp (n x) p - factExp (i x) p - factExp (n x - i x) p)
  have result : Short s (fun x => (∏ p ∈ range (n x+1), f x p) % m x) := by
    apply hn.succ.prodRem hm pos f
    intro Y u x p ctx hp
    have a := hn.lift x ctx
    have b := hi.lift x ctx
    have e := ((a.factorialExp hp).sub (b.factorialExp hp)).sub ((a.sub b).factorialExp hp)
    exact hp.powRem e (hm.lift x ctx) (fun y => pos (x y))
  apply (Short.cond (hi.le_bit hn) result (Short.const s 0)).change
  intro x
  by_cases h : i x ≤ n x
  · simp [h,choose_all_factors h,f]
  · simp [h,Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h)]

#print axioms Short.factorialExp
#print axioms Short.prodRem
#print axioms Short.chooseRem
end Bridge.Workspace
