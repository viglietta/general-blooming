import SolverPolarGrid
import SolverPolarSlope

namespace Bridge.Workspace.Polar
open Finset Rewrite
open FiniteDrawing.FiniteZero Thom
noncomputable section

theorem zero_jet_coeff (n : ℕ) (f : ℕ → ℝ) (y : ℝ)
    (h : ∀ j ≤ n, jet n f j y = 0) : ∀ i ≤ n, f i = 0 := by
  induction n generalizing f with
  | zero =>
    intro i hi
    rw [Nat.eq_zero_of_le_zero hi]
    simpa [jet,Thom.value] using h 0 (le_refl _)
  | succ n ih =>
    have df : ∀ i ≤ n, diff f i = 0 := by
      apply ih
      intro j hj
      rw [← jet_succ]
      exact h (j+1) (Nat.succ_le_succ hj)
    have high (i : ℕ) (hi : i ≤ n) : f (i+1) = 0 := by
      exact (mul_eq_zero.mp (df i hi)).resolve_right (by positivity)
    intro i hi
    cases i with
    | zero =>
      have a := h 0 (Nat.zero_le _)
      rw [jet_zero,Thom.value,sum_range_succ',sum_eq_zero,zero_add,pow_zero,mul_one] at a
      · exact a
      · intro j hj
        rw [high j (Nat.le_of_lt_succ (mem_range.mp hj)),zero_mul]
    | succ j => exact high j (Nat.le_of_succ_le_succ hi)

theorem represent (k M N : ℕ) (c : Table) (x : ℕ → ℝ)
    (ne : ∃ u < (M+1)^k, ∃ b ≤ N, c u b ≠ 0)
    (root : ∀ T, H k M N c 0 T (dot k T x) = 0) :
    ∃ r < N, ∃ v < (M+N+1)^k,
      let T := grid (M+N) v
      let y := dot k T x
      (∀ S, H k M N c r S (dot k S x) = 0) ∧ H k M N c (r+1) T y ≠ 0 ∧
        ∀ i < k, x i = -(dH k M N c r T i y) / H k M N c (r+1) T y := by
  classical
  obtain ⟨u,hu,b,hb,nz⟩ := ne
  obtain ⟨T,hT⟩ := row_nonzero k M c b u hu nz
  let alive := fun j => ∃ S, H k M N c j S (dot k S x) ≠ 0
  have any : ∃ j ≤ N, alive j := by
    by_contra! bad
    apply hT
    apply zero_jet_coeff N _ (dot k T x) _ b hb
    intro j hj
    exact by_contra fun e => bad j hj ⟨T,e⟩
  have one : ∃ j, alive j := by obtain ⟨j,_,hj⟩ := any; exact ⟨j,hj⟩
  have bound : Nat.find one ≤ N := by
    obtain ⟨j,hj,nj⟩ := any
    exact (Nat.find_min' one nj).trans hj
  have hit := Nat.find_spec one
  have pos : Nat.find one ≠ 0 := by
    intro e
    rw [e] at hit
    obtain ⟨S,hS⟩ := hit
    exact hS (root S)
  obtain ⟨r,eq⟩ := Nat.exists_eq_succ_of_ne_zero pos
  have lt : r < N := by omega
  have below (S) : H k M N c r S (dot k S x) = 0 := by
    exact by_contra fun nz => Nat.find_min one (show r < Nat.find one by omega) ⟨S,nz⟩
  rw [eq] at hit
  obtain ⟨S,hS⟩ := hit
  have witness : ∃ v < (M+N+1)^k,
      H k M N c (r+1) (grid (M+N) v) (dot k (grid (M+N) v) x) ≠ 0 := by
    by_contra! zero
    exact hS ((interpolates_H k M N c x (r+1)).zero zero S)
  obtain ⟨v,hv,good⟩ := witness
  exact ⟨r,lt,v,hv,below,good,coordinate k M N c r lt x below _ good⟩

#print axioms represent

end
end Bridge.Workspace.Polar
