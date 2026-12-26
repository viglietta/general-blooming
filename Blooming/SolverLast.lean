import SolverIntFamily

namespace Bridge.Workspace
open Complexity

def lastNZ (d : ℕ → ℤ) : ℕ → ℕ
  | 0 => 0
  | k+1 => if d (k+1) = 0 then lastNZ d k else k+1

theorem lastNZ_le (d : ℕ → ℤ) (n : ℕ) : lastNZ d n ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ k ih => rw [lastNZ]; split <;> omega

theorem lastNZ_exists (d : ℕ → ℤ) (n : ℕ) (h : ∃ j ≤ n, d j ≠ 0) :
    d (lastNZ d n) ≠ 0 := by
  induction n with
  | zero =>
    obtain ⟨j,hj,e⟩ := h
    rw [Nat.eq_zero_of_le_zero hj] at e
    exact e
  | succ k ih =>
    rw [lastNZ]
    split
    · rename_i e
      obtain ⟨j,hj,ne⟩ := h
      have : j ≠ k+1 := fun t => ne (t ▸ e)
      exact ih ⟨j,by omega,ne⟩
    · assumption

theorem lastNZ_ne (d : ℕ → ℤ) (n : ℕ) (h : d 0 ≠ 0) : d (lastNZ d n) ≠ 0 :=
  lastNZ_exists d n ⟨0,Nat.zero_le _,h⟩

theorem lastNZ_high (d : ℕ → ℤ) (n l : ℕ) (h : lastNZ d n < l) (le : l ≤ n) : d l = 0 := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [lastNZ] at h
    split at h
    · rename_i e
      rcases Nat.lt_or_eq_of_le le with lt|rfl
      · exact ih h (Nat.le_of_lt_succ lt)
      · exact e
    · omega

theorem lastNZ_max (d : ℕ → ℤ) (n j : ℕ) (le : j ≤ n) (ne : d j ≠ 0) : j ≤ lastNZ d n :=
  le_of_not_gt fun h => ne (lastNZ_high d n j h le)

theorem IntFamily.last {X : Type} {s : X → Word} {d : X → ℕ → ℤ} {n : X → ℕ}
    (h : IntFamily s d) (hn : Short s n) : Short s (fun x => lastNZ (d x) (n x)) := by
  apply hn.fold (v := fun x => lastNZ (d x))
    (fun x k t => if d x (k+1) = 0 then t else k+1) (Short.const s 0)
  · intro Y u x k t ctx hk ht
    have test := (h x ctx hk.succ).eq_bit (ExactInt.const u 0)
    exact (Short.cond test ht hk.succ).change fun _ => by simp
  · exact fun _ _ => rfl
  · exact fun x k le => (lastNZ_le _ _).trans (by omega)

#print axioms lastNZ_exists
#print axioms lastNZ_high
#print axioms IntFamily.last
end Bridge.Workspace
