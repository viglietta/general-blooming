import SolverTriangularSplit
import SolverSweepRows

namespace Bridge.Workspace.Triangular.BoxCut
open Finset LeanCanny.ETR Extremum BoxBoundary
open FiniteDrawing.FiniteZero FiniteDrawing.FiniteZero.Thom FiniteDrawing.FiniteZero.Sweep
noncomputable section

def Valid {a : ℕ} (P : Set (Fin a → ℝ)) (M : ℕ) (c : ℕ → ℝ) : Prop :=
  (∃ u < (M+1)^a, c u ≠ 0) ∧ ∀ p ∈ frontier P, expand a M c (Formula.extend p) = 0

def Projected (a k M N : ℕ) (c : Polar.Table) (P : (Fin k → ℝ) → Set (Fin a → ℝ)) : Prop :=
  ∀ z, ∃ A ≤ M, ∃ B ≤ N, Valid (P z) M (sectionAt a M c A B z)

def lineAt (a M : ℕ) (c : ℕ → ℝ) (u j : ℕ) := c (j*(M+1)^a+u)

def Bad (a M : ℕ) (c : ℕ → ℝ) (v : ℝ) : Prop :=
  ∃ u < (M+1)^a, (∃ t, value M (lineAt a M c u) t ≠ 0) ∧ value M (lineAt a M c u) v = 0

def Cut {k : ℕ} (a M N : ℕ) (c : Polar.Table) (z : Fin k → ℝ) (v : ℝ) : Prop :=
  ∃ A ≤ M, ∃ B ≤ N, Bad a M (sectionAt (a+1) M c A B z) v

variable {n k M N j : ℕ} {c : ℕ → ℝ} {h : (Fin n → ℝ) → ℝ}

theorem split_digit (hj : j < (M+1)^(k+1)) :
    ∃ u < (M+1)^k, ∃ b ≤ M, b*(M+1)^k+u = j := by
  rw [pow_succ'] at hj
  have p := pow_pos (Nat.succ_pos M) k
  exact ⟨j%(M+1)^k,Nat.mod_lt _ p,j/(M+1)^k,
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul p).mpr hj),Nat.div_add_mod' _ _⟩

theorem live (nz : ∃ i ≤ M, c i ≠ 0) : ∃ t, value M c t ≠ 0 := by
  by_contra! h
  exact Set.Ioo_infinite (show (0:ℝ) < 1 from zero_lt_one)
    ((root_count (d:=M) (f:=c) nz).1.subset (fun t _ => h t))

theorem law {K : Set (Fin n → ℝ)} (ok : Valid (region K h) M c) :
    Both K h M M (lineAt (n+1) M c) := by
  apply both_of_frontier (point_cont n) (realizes_region K h)
  intro T v fr
  have top := expand_top (n+1) M c (Formula.extend (point n T v)) T v
    (point_low T v) (by simp [Formula.extend,point])
  exact top.symm.trans (ok.2 _ fr)

def cubeAt (n M : ℕ) (c : ℕ → ℝ) (u b : ℕ) :=
  lineAt (n+2) M c (b*(M+1)^(n+1)+u)

theorem family_law {K : ℝ → Set (Fin n → ℝ)} (ok : Valid (familyRegion K h) M c) :
    ∀ t, Both (K t) h M M (atParameter M (cubeAt n M c) t) := by
  intro t
  apply both_of_frontier (slice_cont n t) (realizes_family K h t)
  intro T v fr
  let S := Formula.extend (slice n t T v)
  have top := expand_top (n+2) M c S S t (fun _ _ => rfl) (by simp [S,Formula.extend,slice])
  have mid := expand_top (n+1) M (fun u => value M (lineAt (n+2) M c u) t) S T v
    (slice_low t T v) (by simp [S,Formula.extend,slice])
  exact (top.trans mid).symm.trans (ok.2 _ fr)

#print axioms law
#print axioms family_law
end
end Bridge.Workspace.Triangular.BoxCut
