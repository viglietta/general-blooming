import SolverShortDiv
import Mathlib.Data.Nat.Factorization.Basic

namespace Bridge.Workspace.Short
open Complexity
variable {X : Type} {s : X → Word} {n p k : X → ℕ}

private def passed (p k : ℕ) := 2 ≤ p ∧ ∀ m < k, 2 ≤ m → ¬m ∣ p

private theorem passed_succ (p k : ℕ) :
    passed p (k+1) ↔ passed p k ∧ (2 ≤ k → ¬k ∣ p) := by
  constructor
  · rintro ⟨h,e⟩
    exact ⟨⟨h, fun m hm => e m (by omega)⟩, e k (by omega)⟩
  · rintro ⟨⟨h,e⟩,u⟩
    refine ⟨h,fun m hm => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm) with l|rfl
    · exact e m l
    · exact u

theorem prime_bit (hp : Short s p) : Space s (fun x => [decide (Nat.Prime (p x))]) := by
  classical
  let v (x : X) (k : ℕ) := if passed (p x) k then 1 else 0
  have result : Short s (fun x => v x (p x)) := by
    apply hp.fold (v := v)
      (fun x k q => if k < 2 then q else if p x % k = 0 then 0 else q)
    · apply (cond ((const s 2).le_bit hp) (const s 1) (const s 0)).change
      intro x
      simp [v,passed]
    · intro Y u x i q ctx hi hq
      have t := ((hp.lift x ctx).rem hi).zero_bit
      apply (cond (hi.lt_bit (const u 2)) hq (cond t (const u 0) hq)).change
      intro y
      simp
    · intro x i
      by_cases h : i < 2
      · simp [v,passed_succ,h,not_le.mpr h]
      · by_cases d : p x % i = 0 <;>
          simp [v,passed_succ,h,le_of_not_gt h,Nat.dvd_iff_mod_eq_zero,d]
    · intro x i _
      unfold v
      split <;> omega
  apply result.as_bit.change
  intro x
  have eq : passed (p x) (p x) ↔ Nat.Prime (p x) := by
    rw [Nat.prime_def_lt']
    exact and_congr_right fun _ => ⟨fun h m l t => h m t l,fun h m t l => h m l t⟩
  simp [v,eq]

theorem minVal (hn : Short s n) (hp : Short s p) : Short s (fun x => min (n x) (p x)) := by
  apply (cond (hn.le_bit hp) hn hp).change
  intro x
  simp [min_def]

private theorem clip_mul (n m p : ℕ) : min n (m * p) = min n (min n m * p) := by
  rcases le_total m n with h|h
  · rw [min_eq_right h]
  · rw [min_eq_left h]
    by_cases z : p = 0
    · simp [z]
    have e : n ≤ n * p := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero z)
    rw [min_eq_left e,min_eq_left (e.trans (Nat.mul_le_mul_right _ h))]

theorem powMin (hp : Short s p) (hk : Short s k) (hn : Short s n) :
    Short s (fun x => min (n x) (p x ^ k x)) := by
  apply hk.boundedFold hn (v := fun x i => min (n x) (p x ^ i))
    (fun x _ t => min (n x) (t * p x))
  · exact (hn.minVal (const s 1)).change fun _ => by simp
  · intro Y u x i t ctx _ ht
    exact (hn.lift x ctx).minVal (ht.mul (hp.lift x ctx))
  · intro x i
    rw [pow_succ,clip_mul]
  · exact fun _ _ _ => min_le_left _ _

private theorem clip_dvd {n : ℕ} (hn : n ≠ 0) (d : ℕ) :
    n % min (n+1) d = 0 ↔ d ∣ n := by
  rw [← Nat.dvd_iff_mod_eq_zero]
  rcases le_total d (n+1) with h|h
  · rw [min_eq_right h]
  · rw [min_eq_left h]
    exact iff_of_false (fun u => by have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) u; omega)
      (fun u => by have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) u; omega)

private theorem valuation_step (n p k : ℕ) :
    min (k+1) (n.factorization p) =
      if n = 0 then 0 else if p.Prime then
        if n % min (n+1) (p^(k+1)) = 0 then k+1 else min k (n.factorization p)
      else 0 := by
  by_cases hn : n = 0
  · simp [hn]
  by_cases hp : p.Prime
  · simp only [hn,hp,↓reduceIte,clip_dvd hn,hp.pow_dvd_iff_le_factorization hn]
    split <;> omega
  · simp [hp, Nat.factorization_eq_zero_of_not_prime _ hp]

theorem factorization (hn : Short s n) (hp : Short s p) :
    Short s (fun x => (n x).factorization (p x)) := by
  let v (x : X) (k : ℕ) := min k ((n x).factorization (p x))
  have result : Short s (fun x => v x (n x)) := by
    apply hn.fold (v := v)
      (fun x k t => if n x = 0 then 0 else if (p x).Prime then
        if n x % min (n x + 1) (p x ^ (k+1)) = 0 then k+1 else t
      else 0)
    · exact (const s 0).change fun _ => by simp [v]
    · intro Y u x i t ctx hi ht
      have a := hn.lift x ctx
      have b := hp.lift x ctx
      have test := (a.rem (b.powMin hi.succ a.succ)).zero_bit
      have next := cond test hi.succ ht
      apply (cond a.zero_bit (const u 0) (cond b.prime_bit next (const u 0))).change
      intro y
      simp
    · exact fun _ _ => valuation_step _ _ _
    · exact fun x i h => (min_le_left _ _).trans (by omega)
  apply result.change
  intro x
  apply min_eq_right
  by_cases h : n x = 0
  · simp [h]
  · exact (Nat.factorization_lt _ h).le

#print axioms prime_bit
#print axioms powMin
#print axioms factorization
end Bridge.Workspace.Short
