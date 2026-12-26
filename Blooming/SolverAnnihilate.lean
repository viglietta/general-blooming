import SolverSupport
import SolverSeriesPower

namespace Bridge.Workspace.Walk
open Finset

variable (A : ℕ → ℕ → ℤ) (S : Finset ℕ) (i j : ℕ)

theorem cofactor (hi : i ∈ S) (hj : j ∈ S) :
    Small (S.erase i).card (den A S * resolvent A S i j) := by
  by_cases e : i = j
  · subst j
    have eq : den A S * resolvent A S i i = den A (S.erase i) := by
      have d := den_insert A (S.erase i) i (notMem_erase i S)
      rw [insert_erase hi] at d
      rw [resolvent,ite_eq_left rfl,mul_add,mul_one,erase_left A S i i hi,d,factor]
      ring
    rw [eq]
    exact (den_support A _).1
  · rw [resolvent,ite_eq_right e,zero_add,erase_left A S i j hi]
    exact inside A _ i j (mem_erase.mpr ⟨Ne.symm e,hj⟩)

def characteristic (m : ℕ) (A : ℕ → ℕ → ℤ) := (den A (range (2^m))).coeff

@[simp] theorem characteristic_zero (m : ℕ) : characteristic m A 0 = 1 :=
  den_zero _ _

theorem characteristic_high (m n : ℕ) (h : 2^m < n) :
    characteristic m A n = 0 :=
  (den_support A (range (2^m))).1 n (by simpa using h)

theorem annihilate (m : ℕ) (hi : i < 2^m) (hj : j < 2^m) :
    (∑ l ∈ range (2^m+1), characteristic m A l * pow m A (2^m-l) i j) = 0 := by
  have size := card_erase_add_one (mem_range.mpr hi)
  rw [card_range] at size
  have e := cofactor A (range (2^m)) i j (mem_range.mpr hi) (mem_range.mpr hj) (2^m)
    (by omega)
  rw [coeff_mul] at e
  apply Eq.trans _ e
  exact sum_congr rfl fun l _ => by rw [coeff_resolvent _ _ _ _ _ hi hj]; rfl

#print axioms cofactor
#print axioms annihilate
end Bridge.Workspace.Walk
