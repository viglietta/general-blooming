import SolverCompanionSpace

namespace Bridge.Workspace.ScaleAxes
open FiniteDrawing.FiniteZero.Thom Finset
noncomputable section

def scaled (d : ℕ) (c : ℕ → Poly) (R A : Poly) (b : ℕ) : Poly :=
  -c b * R * A ^ (d-b-1)

def bound (D M E : ℕ) : ℕ := M + E + D * (M + E)

variable {D d M E : ℕ} {c : ℕ → Poly} {R A : Poly} {t x : ℝ}

theorem rescale (hd : d ≤ D+1) (ha : A = R * c d)
    (root : (∑ b ∈ range (d+1), (c b).eval t * x ^ b) = 0) :
    (A.eval t * x) ^ (D+1) = ∑ b ∈ range d, (scaled d c R A b).eval t *
      (A.eval t * x) ^ (D+1-d+b) := by
  rw [sum_range_succ] at root
  have top : A.eval t = R.eval t * (c d).eval t := by rw [ha,Polynomial.eval_mul]
  calc
    _ = (-R.eval t * A.eval t ^ D * x ^ (D+1-d)) *
        (∑ b ∈ range d, (c b).eval t * x ^ b) := by
      rw [eq_neg_of_add_eq_zero_left root, mul_pow, pow_succ (A.eval t)]
      have q : x ^ (D+1) = x ^ (D+1-d) * x ^ d := by rw [← pow_add, Nat.sub_add_cancel hd]
      rw [q]
      calc
        _ = A.eval t ^ D * (R.eval t * (c d).eval t) * (x ^ (D+1-d) * x ^ d) := by
          rw [← top]
        _ = _ := by ring
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro b hb
      have lt := mem_range.mp hb
      have q : A.eval t ^ D = A.eval t ^ (d-b-1) * A.eval t ^ (D+1-d+b) := by
        rw [← pow_add,show d-b-1+(D+1-d+b) = D by omega]
      rw [scaled,Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_neg,Polynomial.eval_pow,
        mul_pow,pow_add x,q]
      ring

theorem scaled_degree (hd : d ≤ D+1) (ha : A = R * c d)
    (hc : ∀ b ≤ d, natDegree (c b) ≤ M) (hr : natDegree R ≤ E) {b : ℕ} (hb : b < d) :
    natDegree (scaled d c R A b) ≤ bound D M E := by
  have neg : natDegree (-c b) ≤ M := by
    apply degree_le_iff.mpr
    intro j hj
    simp [coeff_zero_above _ ((hc b hb.le).trans_lt hj)]
  have a : natDegree A ≤ M + E := by
    rw [ha,Nat.add_comm M]
    exact (degree_mul_le _ _).trans (Nat.add_le_add hr (hc d le_rfl))
  have p : natDegree (A ^ (d-b-1)) ≤ D * (M + E) := by
    have pow := prod_degree (fun _ => A) (d-b-1) (M+E) (fun _ _ => a)
    simp only [prod_const,card_range] at pow
    exact pow.trans (Nat.mul_le_mul_right _ (by omega))
  exact (degree_mul_le _ _).trans (Nat.add_le_add
    ((degree_mul_le _ _).trans (Nat.add_le_add neg hr)) p)

def row (D d : ℕ) (c : ℕ → Poly) (R A : Poly) (b j : ℕ) : ℤ :=
  if D+1-d ≤ b then Companion.coeff (scaled d c R A (b-(D+1-d))) j else 0

theorem expanded (hd : d ≤ D+1) (ha : A = R * c d)
    (hc : ∀ b ≤ d, natDegree (c b) ≤ M) (hr : natDegree R ≤ E)
    (int : ∀ b < d, Companion.Integral (scaled d c R A b))
    (root : (∑ b ∈ range (d+1), (c b).eval t * x ^ b) = 0) :
    (A.eval t * x) ^ (D+1) = ∑ b ∈ range (D+1), ∑ j ∈ range (bound D M E + 1),
      (row D d c R A b j : ℝ) * t ^ j * (A.eval t * x) ^ b := by
  rw [rescale hd ha root]
  conv => rhs; arg 1; rw [← Nat.sub_add_cancel hd]
  rw [sum_range_add]
  have low : (∑ b ∈ range (D+1-d), ∑ j ∈ range (bound D M E + 1),
      (row D d c R A b j : ℝ) * t ^ j * (A.eval t * x) ^ b) = 0 := by
    apply sum_eq_zero
    intro b hb
    simp [row,not_le.mpr (mem_range.mp hb)]
  rw [low,zero_add]
  apply sum_congr rfl
  intro b hb
  have lt := mem_range.mp hb
  rw [eval_value (scaled_degree hd ha hc hr lt),value,sum_mul]
  exact sum_congr rfl fun j _ => by simp [row,(int b lt).cast]

end
#print axioms rescale
#print axioms expanded
end Bridge.Workspace.ScaleAxes
