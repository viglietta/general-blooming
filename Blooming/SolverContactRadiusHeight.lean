import SolverContactRadiusPolynomial
import SolverRootSize

namespace FiniteDrawing.FiniteZero.ContactRadius
open Finset Thom
noncomputable section

def grow (D H R : ℕ) := (D+1) * (H * R^D)

def row (g : ℕ → ℤ) (j : ℕ) := (g j : ℝ)

def plug (D R : ℕ) (g : ℕ → ℤ) := ∑ j ∈ range (D+1), g j * ((R^j : ℕ) : ℤ)

def clear (D L : ℕ) (g : ℕ → ℤ) := ∑ j ∈ range (D+1), g j * ((L^(D-j) : ℕ) : ℤ)

variable {D H R : ℕ} {g : ℕ → ℤ}

theorem plug_eq (D R : ℕ) (g : ℕ → ℤ) :
    (plug D R g : ℝ) = value D (row g) R := by
  simp [plug,value,row]

theorem clear_eq {L : ℕ} (hp : 0 < L) (D : ℕ) (g : ℕ → ℤ) :
    (clear D L g : ℝ) = (L : ℝ)^D * value D (row g) (L : ℝ)⁻¹ := by
  have nz : (L : ℝ) ≠ 0 := (Nat.cast_pos.mpr hp).ne'
  rw [clear,Int.cast_sum,value,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have le := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [Int.cast_mul,Int.cast_natCast,Nat.cast_pow,row,pow_sub₀ _ nz le,inv_pow]
  ring

theorem grow_bound {e : ℕ → ℕ} (pos : 0 < R)
    (hg : ∀ j ≤ D, (g j).natAbs ≤ H) (he : ∀ j ≤ D, e j ≤ D) :
    (∑ j ∈ range (D+1), g j * ((R^(e j) : ℕ) : ℤ)).natAbs ≤ grow D H R := by
  apply (Int.natAbs_sum_le _ _).trans
  calc
    _ ≤ ∑ _j ∈ range (D+1), H * R^D := by
      apply sum_le_sum
      intro j hj
      have l := Nat.le_of_lt_succ (mem_range.mp hj)
      rw [Int.natAbs_mul,Int.natAbs_natCast]
      exact Nat.mul_le_mul (hg j l) (Nat.pow_le_pow_right pos (he j l))
    _ = grow D H R := by simp [grow]

theorem plug_bound (pos : 0 < R) (hg : ∀ j ≤ D, (g j).natAbs ≤ H) :
    (plug D R g).natAbs ≤ grow D H R :=
  grow_bound (e:=id) pos hg (fun _ l => l)

theorem clear_bound (pos : 0 < R) (hg : ∀ j ≤ D, (g j).natAbs ≤ H) :
    (clear D R g).natAbs ≤ grow D H R :=
  grow_bound (e:=fun j => D-j) pos hg (fun _ _ => Nat.sub_le _ _)

theorem large_ne (nz : ∃ j ≤ D, g j ≠ 0) (hg : ∀ j ≤ D, (g j).natAbs ≤ H)
    {x : ℝ} (high : (H : ℝ) + 1 < x) : value D (row g) x ≠ 0 := by
  intro eq
  apply high.not_ge
  apply (le_abs_self _).trans
  obtain ⟨j,hj,ne⟩ := nz
  apply root_height (N:=D) (fun k => g k.val) ⟨⟨j,Nat.lt_succ_of_le hj⟩,ne⟩
    (fun k => hg k.val (Nat.le_of_lt_succ k.isLt))
  rw [value,← Fin.sum_univ_eq_sum_range] at eq
  exact eq

theorem small_ne (nz : ∃ j ≤ D, g j ≠ 0) (hg : ∀ j ≤ D, (g j).natAbs ≤ H)
    {L : ℕ} (high : H+1 < L)
    {x : ℝ} (pos : 0 < x) (small : x ≤ (L : ℝ)⁻¹) : value D (row g) x ≠ 0 := by
  intro eq
  have hl : (H : ℝ) + 1 < (L : ℝ) := by exact_mod_cast high
  have hi : (L : ℝ) ≤ x⁻¹ := by
    simpa only [one_div,inv_inv] using one_div_le_one_div_of_le pos small
  apply (hl.trans_le hi).not_ge
  apply (le_abs_self _).trans
  obtain ⟨j,hj,ne⟩ := nz
  apply inv_root_height (N:=D) (fun k => g k.val) ⟨⟨j,Nat.lt_succ_of_le hj⟩,ne⟩
    (fun k => hg k.val (Nat.le_of_lt_succ k.isLt)) _ pos.ne'
  rw [value,← Fin.sum_univ_eq_sum_range] at eq
  exact eq

#print axioms large_ne
#print axioms small_ne
end
end FiniteDrawing.FiniteZero.ContactRadius
