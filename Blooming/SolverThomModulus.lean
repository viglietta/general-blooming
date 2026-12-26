import SolverGramTestThom

namespace FiniteDrawing.FiniteZero.Thom
open Finset Complexity Bridge.Workspace Bridge.Workspace.SignHash
open scoped Classical
noncomputable section

private def best (v : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => if v (best v n) < v (n+1) then n+1 else best v n

private theorem best_le (v : ℕ → ℕ) (n : ℕ) : best v n ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [best]
    split <;> omega

private theorem best_max (v : ℕ → ℕ) (n j : ℕ) (le : j ≤ n) : v j ≤ v (best v n) := by
  induction n with
  | zero => rw [show j = 0 by omega,best]
  | succ n ih =>
    rw [best]
    rcases Nat.eq_or_lt_of_le le with e|lt
    · rw [e]
      split <;> omega
    · have := ih (Nat.le_of_lt_succ lt)
      split <;> omega

private theorem best_first (v : ℕ → ℕ) (n j : ℕ) (lt : j < best v n) :
    v j < v (best v n) := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero j lt)
  | succ n ih =>
    rw [best] at lt ⊢
    by_cases e : v (best v n) < v (n+1) <;> simp only [e,↓reduceIte] at lt ⊢
    · exact lt_of_le_of_lt (best_max v n j (Nat.le_of_lt_succ lt)) (by assumption)
    · exact ih lt

def modulus (d : ℕ) (f : ℕ → ℝ) : ℕ :=
  best (fun j => count d f (j+1)) (2*bits d) + 1

theorem modulus_pos (d : ℕ) (f : ℕ → ℝ) : 0 < modulus d f := Nat.succ_pos _

theorem modulus_le (d : ℕ) (f : ℕ → ℝ) : modulus d f ≤ limit d :=
  Nat.succ_le_succ (best_le _ _)

theorem modulus_good {d : ℕ} {f : ℕ → ℝ} (nz : ∃ j ≤ d, f j ≠ 0) :
    Good d f (modulus d f) := by
  apply (good_iff_max nz (modulus_pos d f) (modulus_le d f)).mpr
  intro k hk le
  cases k with
  | zero => exact False.elim (Nat.lt_irrefl 0 hk)
  | succ j => exact best_max (fun t => count d f (t+1)) (2*bits d) j (Nat.le_of_succ_le_succ le)

theorem modulus_first {d m : ℕ} {f : ℕ → ℝ} (nz : ∃ j ≤ d, f j ≠ 0)
    (pos : 0 < m) (good : Good d f m) : modulus d f ≤ m := by
  by_contra! lt
  have le := lt.le.trans (modulus_le d f)
  have mx := (good_iff_max nz pos le).mp good _ (modulus_pos d f) (modulus_le d f)
  cases m with
  | zero => exact False.elim (Nat.lt_irrefl 0 pos)
  | succ j =>
    exact (not_lt_of_ge mx) (best_first (fun t => count d f (t+1)) (2*bits d) j
      (Nat.lt_of_succ_lt_succ lt))

variable {X : Type} {s : X → Word} {d m i : X → ℕ} {f : X → ℕ → ℝ}
    {q : X → ℝ → ℤ} {r : X → Finset ℝ}

theorem bits_space (hd : Short s d) : Short s (fun x => bits (d x)) :=
  ((((Short.const s 2).mul hd).mul hd).mul hd).succ

theorem limit_space (hd : Short s d) : Short s (fun x => limit (d x)) :=
  ((Short.const s 2).mul (bits_space hd)).succ

theorem width_space (hd : Short s d) : Short s (fun x => width (d x)) :=
  (((Short.const s 2).mul hd).mul (limit_space hd)).succ

namespace RootMoments
variable (h : RootMoments s d f q r) (hd : Short s d)
    (nz : ∀ x, ∃ j ≤ d x, f x j ≠ 0) (roots : ∀ x a, a ∈ r x ↔ value (d x) (f x) a = 0)
include h hd nz roots

theorem count_space (hm : Short s m) (pos : ∀ x, 0 < m x) :
    Short s (fun x => count (d x) (f x) (m x)) := by
  let C (x : X) (n : ℕ) := ∑ i ∈ range n, if occupied (d x) (f x) (m x) i then 1 else 0
  have out : Short s (fun x => C x (width (d x))) := by
    apply (width_space hd).fold (v:=C)
      (fun x i v => v + if occupied (d x) (f x) (m x) i then 1 else 0)
    · exact (Short.const s 0).change fun _ => by simp [C]
    · intro Y u x i v ctx hi hv
      have L : RootMoments u (d ∘ x) (f ∘ x) (q ∘ x) (r ∘ x) := h.lift x ctx
      have bit := L.occupied_space (hd.lift x ctx) (fun y => nz (x y))
        (fun y => roots (x y)) (hm.lift x ctx) (fun y => pos (x y)) hi
      apply (hv.add (Short.cond bit (Short.const u 1) (Short.const u 0))).change
      intro y
      simp
    · intro x n
      exact sum_range_succ _ _
    · intro x n hn
      calc
        C x n ≤ ∑ _i ∈ range n, (1 : ℕ) := by
          apply sum_le_sum
          intro j _
          split <;> decide
        _ = n := by simp
        _ ≤ _ := by omega
  exact out.change fun _ => (count_sum _ _ _).symm

theorem modulus_space : Short s (fun x => modulus (d x) (f x)) := by
  let N (x : X) := 2*bits (d x)
  let V (x : X) (j : ℕ) := count (d x) (f x) (j+1)
  have hn : Short s N := (Short.const s 2).mul (bits_space hd)
  have out : Short s (fun x => best (V x) (N x)) := by
    apply hn.fold (v:=fun x => best (V x))
      (fun x j a => if V x a < V x (j+1) then j+1 else a) (Short.const s 0)
    · intro Y u x j a ctx hj ha
      have L : RootMoments u (d ∘ x) (f ∘ x) (q ∘ x) (r ∘ x) := h.lift x ctx
      have val (b : Y → ℕ) (hb : Short u b) : Short u (fun y => V (x y) (b y)) :=
        L.count_space (hd.lift x ctx) (fun y => nz (x y)) (fun y => roots (x y))
          hb.succ (fun _ => Nat.succ_pos _)
      apply (Short.cond ((val _ ha).lt_bit (val _ hj.succ)) hj.succ ha).change
      intro y
      simp
    · intro x j
      rw [best]
    · intro x j hj
      exact (best_le _ _).trans (by omega)
  exact out.succ

theorem canonical_occupied (hi : Short s i) :
    Space s (fun x => [decide (occupied (d x) (f x) (modulus (d x) (f x)) (i x))]) :=
  h.occupied_space hd nz roots (h.modulus_space hd nz roots) (fun _ => modulus_pos _ _) hi

end RootMoments
end

#print axioms modulus_good
#print axioms modulus_first
#print axioms RootMoments.canonical_occupied
end FiniteDrawing.FiniteZero.Thom
