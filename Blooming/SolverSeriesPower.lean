import SolverHit
import SolverWalk
import SolverSplitVertex

namespace Bridge.Workspace.Walk
open Finset

def resolvent (A : ℕ → ℕ → ℤ) (S : Finset ℕ) (i j : ℕ) : Series :=
  (if i = j then 1 else 0) + E A S i j

theorem resolvent_step (A : ℕ → ℕ → ℤ) (S : Finset ℕ) (i j : ℕ) (hj : j ∈ S) :
    resolvent A S i j = (if i = j then 1 else 0) +
      ∑ k ∈ S, step (A i k) * resolvent A S k j := by
  rw [resolvent,expand A S i j]
  simp [resolvent,mul_add,mul_ite,sum_add_distrib,hj]

@[simp] theorem coeff_resolvent_zero (A : ℕ → ℕ → ℤ) (S : Finset ℕ) (i j : ℕ) :
    (resolvent A S i j).coeff 0 = if i = j then 1 else 0 := by
  by_cases e : i = j <;> simp [resolvent,e,segment]

theorem coeff_resolvent_succ (A : ℕ → ℕ → ℤ) (S : Finset ℕ) (i j n : ℕ) (hj : j ∈ S) :
    (resolvent A S i j).coeff (n+1) = ∑ k ∈ S, A i k * (resolvent A S k j).coeff n := by
  rw [resolvent_step A S i j hj]
  by_cases e : i = j <;> simp [e]

theorem coeff_resolvent (m : ℕ) (A : ℕ → ℕ → ℤ) (i j n : ℕ)
    (hi : i < 2^m) (hj : j < 2^m) :
    (resolvent A (range (2^m)) i j).coeff n = pow m A n i j := by
  induction n generalizing i with
  | zero => rw [coeff_resolvent_zero,pow]
  | succ n ih =>
    rw [coeff_resolvent_succ A _ i j n (mem_range.mpr hj),pow_left m A n i j hi hj]
    exact sum_congr rfl fun k hk => by rw [ih k (mem_range.mp hk)]

#print axioms resolvent_step
#print axioms coeff_resolvent
end Bridge.Workspace.Walk
