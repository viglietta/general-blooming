import SolverDegree

namespace Bridge.Workspace

def homog (f : ℕ → ℤ) (d : ℕ) (p q : ℤ) :=
  ∑ j ∈ Finset.range (d+1), f j * p^j * q^(d-j)

theorem homog_spec (f : ℕ → ℤ) (d : ℕ) (p q : ℤ) (hq : 0 < q) :
    (homog f d p q : ℝ) = (q:ℝ)^d *
      ∑ j ∈ Finset.range (d+1), (f j : ℝ) * ((p:ℝ)/(q:ℝ))^j := by
  unfold homog
  rw [Int.cast_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hd := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hq' : (q:ℝ)^j ≠ 0 := by positivity
  rw [Int.cast_mul,Int.cast_mul,Int.cast_pow,Int.cast_pow,div_pow,
    ← mul_div_assoc,← mul_div_assoc,eq_div_iff hq',mul_assoc,← pow_add,
    Nat.sub_add_cancel hd,mul_comm]

theorem homog_fin (f : ℕ → ℤ) (d : ℕ) (p q : ℤ) (hq : 0 < q) :
    (homog f d p q : ℝ) = (q:ℝ)^d *
      ∑ j : Fin (d+1), (f j.val : ℝ) * ((p:ℝ)/(q:ℝ))^j.val := by
  rw [homog_spec f d p q hq, ← Fin.sum_univ_eq_sum_range]

theorem homog_coeff {d : ℕ} (f : ℕ → ℤ) (c : Fin (d+1) → ℤ)
    (h : ∀ j : Fin (d+1), f j.val = c j) (p q : ℤ) (hq : 0 < q) :
    (homog f d p q : ℝ) = (q:ℝ)^d *
      ∑ j : Fin (d+1), (c j : ℝ) * ((p:ℝ)/(q:ℝ))^j.val := by
  rw [homog_fin f d p q hq]
  simp_rw [h]

theorem homog_shift (f : ℕ → ℤ) (d : ℕ) (p q : ℤ) :
    homog f (d+1) p q = p * homog (fun j => f (j+1)) d p q + f 0 * q^(d+1) := by
  unfold homog
  rw [Finset.sum_range_succ',Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    dsimp only
    rw [Nat.add_sub_add_right,pow_succ]
    ac_rfl
  · simp

theorem homog_pad (f : ℕ → ℤ) (d e : ℕ) (p q : ℤ) (h : d ≤ e)
    (z : ∀ j, d < j → j ≤ e → f j = 0) :
    homog f e p q = homog f d p q * q^(e-d) := by
  unfold homog
  rw [Finset.sum_mul]
  have he : (∑ j ∈ Finset.range (e+1), f j * p^j * q^(e-j)) =
      ∑ j ∈ Finset.range (d+1), f j * p^j * q^(e-j) := by
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro j he hd
    rw [Finset.mem_range] at he hd
    rw [z j (by omega) (by omega),zero_mul,zero_mul]
  rw [he]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [mul_assoc _ (q^(d-j)),← pow_add,show d-j+(e-d) = e-j by omega]

#print axioms homog_spec
#print axioms homog_fin
#print axioms homog_coeff
#print axioms homog_shift
#print axioms homog_pad
end Bridge.Workspace
