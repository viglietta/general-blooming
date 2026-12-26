import SolverTriangularPair

namespace Bridge.Workspace.Triangular.Fixed
open Rewrite Finset
noncomputable section

variable {k H L i t : ℕ} {d : ℕ → ℕ} {e : Powers}

theorem spread (x s : ℝ) {r H : ℕ} (le : r ≤ H) :
    s^(H-r) * (x*s)^r = x^r * s^H := by
  rw [mul_pow,mul_left_comm,← pow_add,Nat.sub_add_cancel le]

private theorem split_product {i k : ℕ} (p : ℕ → ℝ) (hi : i < k)
    (tail : ∀ j, i < j → j < k → p j = 1) :
    (∏ j ∈ range k, p j) = (∏ j ∈ range i, p j) * p i := by
  rw [← prod_range_succ]
  symm
  apply prod_subset (range_mono hi)
  intro j hj ne
  exact tail _ (Nat.lt_of_not_ge (fun l => ne (mem_range.mpr (Nat.lt_succ_of_le l)))) (mem_range.mp hj)

theorem Format.expansion (h : Format k H L d e) (s x : ℕ → ℝ)
    (hi : i < k) (ht : t < L) (u : ℕ) (hu : u/2 = i) :
    mon (2*k) (pair s x) (homogeneous H d e u t) =
      mon i x (e i t) * (∏ j ∈ range i, s j ^ H) *
      (if u % 2 = 0 then 1 else x i ^ (e i t i % d i) * s i ^ (d i - 1)) := by
  let P (j) := s j ^ homogeneous H d e u t (2*j) *
    (x j * s j) ^ homogeneous H d e u t (2*j+1)
  have even (j : ℕ) : (2*j) % 2 = 0 := by omega
  have odd (j : ℕ) : (2*j+1) % 2 ≠ 0 := by omega
  have left (j : ℕ) : (2*j) / 2 = j := by omega
  have right (j : ℕ) : (2*j+1) / 2 = j := by omega
  have before (j : ℕ) (hj : j ∈ range i) :
      P j = x j ^ e i t j * s j ^ H := by
    have prior := h.prior i hi t ht j (mem_range.mp hj)
    simpa only [P,homogeneous,hu,left,right,even,odd,mem_range.mp hj,↓reduceIte] using
      spread (x j) (s j) prior
  have after (j : ℕ) (hj : i < j) (_ : j < k) : P j = 1 := by
    simp [P,homogeneous,hu,left,right,hj.not_gt,hj.ne']
  have at_i : P i = if u % 2 = 0 then 1
      else x i ^ (e i t i % d i) * s i ^ (d i - 1) := by
    split
    · rename_i a
      simp [P,homogeneous,hu,left,right,a]
    · rename_i a
      have r := Nat.mod_lt (e i t i) (h.order i hi).1
      simpa only [P,homogeneous,hu,left,right,even,odd,a,lt_self_iff_false,↓reduceIte]
        using spread (x i) (s i) (show e i t i % d i ≤ d i - 1 by omega)
  rw [mon,prod_pairs]
  simp only [pair_even,pair_odd]
  exact (split_product P hi after).trans (by rw [at_i,prod_congr rfl before,prod_mul_distrib]; rfl)

#print axioms Format.expansion
end
end Bridge.Workspace.Triangular.Fixed
