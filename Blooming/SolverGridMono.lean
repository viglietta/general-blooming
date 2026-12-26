import SolverGridDefs
import SolverTensor

namespace Bridge.Workspace.Grid
open Finset Rewrite Radix

theorem mono_lt (k D : ℕ) (p : ℕ → ℕ) (h : weight k p ≤ D) :
    ∀ j < k, p j < D+1 := by
  intro j hj
  have le : p j ≤ weight k p :=
    single_le_sum (f:=p) (fun _ _ => Nat.zero_le _) (mem_range.mpr hj)
  exact Nat.lt_succ_of_le (le.trans h)

theorem grid_delta (k D : ℕ) (p : ℕ → ℕ) (hp : ∀ j < k, p j < D+1)
    (s : ℝ) (v : ℕ) (hv : v < (D+1)^k) :
    (∏ j ∈ range k, if p j = digits D v j then s else 0) =
      if v = pack (D+1) k p then s^k else 0 := by
  split
  · rename_i e
    subst v
    calc
      _ = ∏ _j ∈ range k, s := by
        apply prod_congr rfl
        intro j hj
        exact ite_eq_left (get_pack _ _ _ (Nat.succ_pos _) hp _ (mem_range.mp hj)).symm
      _ = _ := by simp
  · rename_i ne
    have mismatch : ∃ j < k, p j ≠ digits D v j := by
      by_contra! same
      apply ne
      refine (pack_get (D+1) k v (Nat.succ_pos _) hv).symm.trans ?_
      exact sum_congr rfl fun j hj =>
        congrArg (· * (D+1)^j) (same j (mem_range.mp hj)).symm
    obtain ⟨j,hj,e⟩ := mismatch
    exact prod_eq_zero (mem_range.mpr hj) (ite_eq_right e)

theorem exponent_pack (k D : ℕ) (p : ℕ → ℕ) (h : weight k p ≤ D)
    (j : ℕ) (hj : j < k) :
    exponent k D (pack (D+1) k p) j = p j := by
  have same (i : ℕ) (hi : i < k) : digits D (pack (D+1) k p) i = p i :=
    get_pack _ _ _ (Nat.succ_pos _) (mono_lt k D p h) i hi
  have e : weight k (digits D (pack (D+1) k p)) = weight k p :=
    sum_congr rfl fun i hi => same i (mem_range.mp hi)
  rw [exponent,e,ite_eq_left h,same _ hj]

theorem mono_extract (k D : ℕ) (w : ℕ → ℕ → ℤ) (hw : Moments D w)
    (p : ℕ → ℕ) (h : weight k p ≤ D) (v : ℕ) (hv : v < (D+1)^k) :
    (∑ u ∈ range ((D+1)^k), (∏ j ∈ range k, (digits D u j : ℝ)^p j) *
      (kernel k D w v u : ℝ)) =
      if v = pack (D+1) k p then (scale D w : ℝ)^k else 0 := by
  let f (j u : ℕ) := (u : ℝ)^p j * (coeff D w (digits D v j) u : ℝ)
  have hp := mono_lt k D p h
  refine Eq.trans ?_ ((sum_grid (D+1) k f).trans ?_)
  · apply sum_congr rfl
    intro u _
    rw [kernel,Int.cast_prod,← prod_mul_distrib]
    rfl
  · rw [← grid_delta k D p hp _ v hv]
    apply prod_congr rfl
    intro j hj
    have hr : digits D v j ≤ D := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
    exact coeff_moment hw hr (Nat.le_of_lt_succ (hp j (mem_range.mp hj)))

theorem interpolate_mono (k D : ℕ) (w : ℕ → ℕ → ℤ) (hw : Moments D w)
    (z : ℕ → ℝ) (p : ℕ → ℕ) (h : weight k p ≤ D) :
    interpolate k D w z (fun u => ∏ j ∈ range k, (digits D u j : ℝ)^p j) =
      (scale D w : ℝ)^k * ∏ j ∈ range k, z j ^ p j := by
  have ht := pack_lt (D+1) k p (Nat.succ_pos _) (mono_lt k D p h)
  unfold interpolate
  rw [sum_eq_single_of_mem _ (mem_range.mpr ht)]
  · rw [mono_extract k D w hw p h _ ht,ite_eq_left rfl]
    apply congrArg ((scale D w : ℝ)^k * ·)
    apply prod_congr rfl
    intro j hj
    rw [exponent_pack k D p h j (mem_range.mp hj)]
  · intro v hv ne
    rw [mono_extract k D w hw p h _ (mem_range.mp hv),ite_eq_right ne,zero_mul]

#print axioms interpolate_mono
end Bridge.Workspace.Grid
