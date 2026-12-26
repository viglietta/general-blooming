import SolverToeplitz
import SolverSeries
import SolverHit

namespace Bridge.Workspace.Walk

section Exchange
variable {R : Type} [CommMonoid R] (F : Finset ℕ → ℕ → R)

private def sweep (S : Finset ℕ) := ∏ i ∈ S, F (S.filter (· < i)) i

private theorem sweep_last (S : Finset ℕ) (h : ℕ) (top : ∀ i ∈ S, i < h) :
    sweep F (insert h S) = sweep F S * F S h := by
  have nh : h ∉ S := fun hS => (top h hS).false
  have earlier (i : ℕ) (le : i ≤ h) :
      (insert h S).filter (· < i) = S.filter (· < i) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_insert]
    by_cases eq : j = h
    · subst j
      simp [not_lt.mpr le]
    · simp [eq]
  unfold sweep
  rw [Finset.prod_insert nh,earlier h le_rfl,Finset.filter_eq_self.mpr top,mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [earlier i (top i hi).le]

private theorem sweep_insert
    (swap : ∀ S h i, h ∉ S → i ∉ S → F S h * F (insert h S) i = F S i * F (insert i S) h)
    (S : Finset ℕ) (h : ℕ) (nh : h ∉ S) :
    sweep F (insert h S) = sweep F S * F S h := by
  induction S using Finset.induction_on_max generalizing h with
  | empty => exact sweep_last F _ h (by simp)
  | insert i S top ih =>
    obtain ⟨ne,n⟩ : h ≠ i ∧ h ∉ S := by simpa [Finset.mem_insert] using nh
    have ni : i ∉ S := fun e => (top i e).false
    rcases lt_or_gt_of_ne ne with l|g
    · have top' : ∀ j ∈ insert h S, j < i := by
        intro j h
        rcases Finset.mem_insert.mp h with rfl|mem
        · exact l
        · exact top j mem
      rw [Finset.insert_comm,sweep_last F _ _ top',sweep_last F _ _ top,ih _ n,
        _root_.mul_assoc,_root_.mul_assoc,swap S h i n ni]
    · apply sweep_last F
      intro j h
      rcases Finset.mem_insert.mp h with rfl|mem
      · exact g
      · exact (top j mem).trans g
end Exchange

variable (A : ℕ → ℕ → ℤ)

def den (S : Finset ℕ) : Series := ∏ i ∈ S, factor A (S.filter (· < i)) i

theorem factor_swap (S : Finset ℕ) (h i : ℕ) (nh : h ∉ S) (ni : i ∉ S) :
    factor A S h * factor A (insert h S) i = factor A S i * factor A (insert i S) h := by
  change factor A S h * (1 - E A (insert h S) i i) = factor A S i * (1 - E A (insert i S) h h)
  rw [mul_sub,mul_sub,hit A S h i i nh,
    hit A S i h h ni]
  unfold factor
  ring

@[simp] theorem den_empty : den A ∅ = 1 := by simp [den]

theorem den_insert (S : Finset ℕ) (h : ℕ) (nh : h ∉ S) :
    den A (insert h S) = den A S * factor A S h :=
  sweep_insert (factor A) (factor_swap A) S h nh

@[simp] theorem den_zero (S : Finset ℕ) : (den A S).coeff 0 = 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert h S nh ih => simp [den_insert A S h nh,coeff_mul,ih,factor,segment]

theorem den_coeffs (n j : ℕ) :
    (den A (Finset.range n)).coeff j = coeffs (fun t => (factor A (Finset.range t) t).coeff) n j := by
  induction n generalizing j with
  | zero => simp [coeffs]
  | succ n ih =>
    rw [Finset.range_add_one,den_insert A _ n Finset.notMem_range_self,coeff_mul,coeffs]
    exact Finset.sum_congr rfl fun i _ => congrArg (fun a => a * (factor A (Finset.range n) n).coeff (j-i)) (ih i)

#print axioms den_empty
#print axioms den_insert
#print axioms den_zero
#print axioms den_coeffs
end Bridge.Workspace.Walk
