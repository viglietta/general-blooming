import SolverHashModulus
import SolverRadix
import Mathlib.Data.Nat.ModEq

namespace Bridge.Workspace.SignHash
open Finset Radix

def bits (d : ℕ) := 2*d*d*d+1
def limit (d : ℕ) := 2*bits d+1
def width (d : ℕ) := 2*d*limit d+1

variable {d : ℕ}

def key (m : ℕ) (s : Fin d → ℕ) := ∑ j, (3^j.val % m) * s j
def code (s : Fin d → ℕ) := ∑ j, 3^j.val * s j

theorem key_lt {m : ℕ} (hm : 0 < m) (le : m ≤ limit d)
    (s : Fin d → ℕ) (h : ∀ j, s j < 3) : key m s < width d := by
  apply Nat.lt_succ_of_le
  calc
    _ ≤ ∑ _j : Fin d, limit d * 2 :=
      sum_le_sum fun j _ => Nat.mul_le_mul ((Nat.mod_lt _ hm).le.trans le)
        (Nat.le_of_lt_succ (h j))
    _ = 2*d*limit d := by simp; ac_rfl

theorem key_mod (m : ℕ) (s : Fin d → ℕ) : key m s % m = code s % m := by
  unfold code key
  rw [sum_nat_mod,sum_nat_mod _ m (fun j : Fin d => 3^j.val * s j)]
  simp only [Nat.mod_mul_mod]

private def digit (s : Fin d → ℕ) (j : ℕ) := if h : j < d then s ⟨j,h⟩ else 0

private theorem packed (s : Fin d → ℕ) : code s = pack 3 d (digit s) := by
  unfold pack
  rw [← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun j _ => by simp [digit,Nat.mul_comm]

private theorem valid {s : Fin d → ℕ} (hs : ∀ j, s j < 3) :
    ∀ j < d, digit s j < 3 := by
  intro j hj
  simpa only [digit,dite_eq_left hj] using hs ⟨j,hj⟩

theorem code_lt {s : Fin d → ℕ} (hs : ∀ j, s j < 3) : code s < 2^(2*d) := by
  rw [packed,pow_mul]
  exact lt_of_lt_of_le (pack_lt _ _ _ (by decide) (valid hs)) (Nat.pow_le_pow_left (by decide) _)

theorem code_inj {s t : Fin d → ℕ} (hs : ∀ j, s j < 3) (ht : ∀ j, t j < 3)
    (e : code s = code t) : s = t := by
  rw [packed,packed] at e
  funext j
  have a := get_pack 3 d _ (by decide) (valid hs) j.val j.isLt
  have b := get_pack 3 d _ (by decide) (valid ht) j.val j.isLt
  rw [e] at a
  simpa [digit] using a.symm.trans b

theorem separates {α : Type*} [Fintype α] (s : α → Fin d → ℕ)
    (h : ∀ x j, s x j < 3) (c : Fintype.card α ≤ d) :
    ∃ m, 0 < m ∧ m ≤ limit d ∧ ∀ x y, key m (s x) = key m (s y) → s x = s y := by
  classical
  let diff (x y : α) := if code (s x) < code (s y) then code (s y) - code (s x) else 1
  let q := ∏ x, ∏ y, diff x y
  have positive : 0 < q := by
    apply prod_pos
    intro x _
    apply prod_pos
    intro y _
    unfold diff
    split <;> omega
  have small : q < 2^(bits d) := by
    calc
      _ ≤ ∏ _x : α, ∏ _y : α, 2^(2*d) := by
        apply prod_le_prod
        intro x _
        apply prod_le_prod
        intro y _
        unfold diff
        split
        · exact (Nat.sub_le _ _).trans (code_lt (h y)).le
        · exact Nat.one_le_two_pow
      _ = 2^(2*d*Fintype.card α*Fintype.card α) := by
        simp only [prod_const,card_univ,pow_mul]
      _ < _ := by
        apply Nat.pow_lt_pow_right (by decide)
        exact Nat.lt_succ_of_le (Nat.mul_le_mul (Nat.mul_le_mul_left _ c) c)
  obtain ⟨m,lo,hi,avoid⟩ := avoids q (bits d) positive small
  have lt (x y : α) (e : key m (s x) = key m (s y)) : ¬code (s x) < code (s y) := by
    intro less
    have rem : Nat.ModEq m (code (s x)) (code (s y)) := by
      rw [Nat.ModEq,← key_mod,← key_mod,e]
    have dvd : m ∣ diff x y := by
      unfold diff
      rw [ite_eq_left less]
      exact rem.dvd'
    apply avoid
    exact (dvd.trans (dvd_prod_of_mem (diff x) (mem_univ y))).trans
      (dvd_prod_of_mem (fun t => ∏ w, diff t w) (mem_univ x))
  refine ⟨m,by omega,hi,fun x y e => code_inj (h x) (h y) ?_⟩
  exact le_antisymm (le_of_not_gt (lt y x e.symm)) (le_of_not_gt (lt x y e))

#print axioms separates
#print axioms key_lt
end Bridge.Workspace.SignHash
