import SolverFold
import SolverShortExtra

namespace Bridge.Workspace
open Complexity

namespace Short
variable {X : Type} {s : X → Word} {n b : X → ℕ}

theorem cond {test : X → Bool} (c : Space s (fun x => [test x])) (a : Short s n)
    (d : Short s b) : Short s (fun x => if test x then n x else b x) := by
  obtain ⟨_,h,e⟩ := a
  obtain ⟨_,k,r⟩ := d
  refine ⟨_,c.cond h k,fun x => ?_⟩
  cases t : test x <;> simp [t,e,r]

theorem boundedFoldOn (hn : Short s n) (hb : Short s b) {v : X → ℕ → ℕ}
    (f : X → ℕ → ℕ → ℕ) (start : Short s (fun x => v x 0)) (fast : ShortStep s f)
    (go : ∀ x k, k < n x → v x (k+1) = f x k (v x k))
    (size : ∀ x k, k ≤ n x → v x k ≤ b x) : Short s (fun x => v x (n x)) := by
  let w (x : X) (k : ℕ) := v x (min k (n x))
  let step (x : X) (k a : ℕ) := if k < n x then f x k a else a
  have init : Short s (fun x => w x 0) := start.change fun _ => by simp [w]
  have run : ShortStep s step := by
    intro Y u x j k ctx hj hk
    apply (cond (hj.lt_bit (hn.lift x ctx)) (fast x ctx hj hk) hk).change
    intro y
    simp [step]
  have next (x : X) (k : ℕ) : w x (k+1) = step x k (w x k) := by
    by_cases h : k < n x
    · simp only [w,step,h,↓reduceIte,min_eq_left h.le,min_eq_left (Nat.succ_le_of_lt h),go x k h]
    · have e := Nat.le_of_not_lt h
      simp only [w,step,h,↓reduceIte,min_eq_right e,min_eq_right (e.trans (Nat.le_succ k))]
  have le (x : X) (k : ℕ) (_ : k ≤ n x + b x) : w x k ≤ n x + b x + 2 :=
    (size x _ (min_le_right _ _)).trans (by omega)
  apply ((hn.add hb).fold (v := w) step init run next le).change
  intro x
  simp [w]

theorem boundedFold (hn : Short s n) (hb : Short s b) {v : X → ℕ → ℕ}
    (f : X → ℕ → ℕ → ℕ) (start : Short s (fun x => v x 0)) (fast : ShortStep s f)
    (go : ∀ x k, v x (k+1) = f x k (v x k))
    (size : ∀ x k, k ≤ n x → v x k ≤ b x) : Short s (fun x => v x (n x)) :=
  hn.boundedFoldOn hb (v := v) f start fast (fun x k _ => go x k) size

#print axioms cond
#print axioms boundedFoldOn
#print axioms boundedFold
end Short
end Bridge.Workspace
