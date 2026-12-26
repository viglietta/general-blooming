import SolverRewrite

namespace Bridge.Workspace.Rewrite
open Finset

theorem rest_add (D i : ℕ) (p : ℕ → ℕ) (hi : D < p i) :
    p = fun j => rest D i p j + unit i (D+1) j := by
  funext j
  by_cases e : j = i
  · subst j
    simp [rest,unit,Nat.sub_add_cancel hi]
  · simp [rest,unit,e]

theorem rest_weight (k D i : ℕ) (p : ℕ → ℕ) (hi : i < k) (hp : D < p i) :
    weight k p = weight k (rest D i p) + (D+1) := by
  conv => lhs; rw [rest_add D i p hp]
  simp [weight,sum_add_distrib,unit,hi]

theorem next_weight (k D B a i : ℕ) (p e : ℕ → ℕ) (hi : i < k)
    (hp : D < p i) (h : a + weight k p ≤ B) (deg : weight k e ≤ D) :
    a+1 + weight k (nextExp D B i p e) ≤ B ∧
      ∀ j < k, nextExp D B i p e j = rest D i p j + e j := by
  have low : a+1 + weight k (fun j => rest D i p j + e j) ≤ B := by
    rw [rest_weight k D i p hi hp] at h
    simp only [weight,sum_add_distrib] at *
    omega
  have eq (j : ℕ) (hj : j < k) : nextExp D B i p e j = rest D i p j + e j := by
    have u : rest D i p j + e j ≤ weight k (fun t => rest D i p t + e t) :=
      single_le_sum (f:=fun t => rest D i p t + e t) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr hj)
    exact Nat.mod_eq_of_lt (by omega)
  have total : weight k (nextExp D B i p e) = weight k (fun j => rest D i p j + e j) :=
    sum_congr rfl fun j hj => eq j (mem_range.mp hj)
  exact ⟨total.symm ▸ low,eq⟩

theorem term_reduce (k D B L a i : ℕ) (p : ℕ → ℕ) (e : Powers) (c : Coefs)
    (z : ℝ × (ℕ → ℝ)) (hz : System k D L e c z) (hi : i < k)
    (hp : D < p i) (h : a + weight k p ≤ B) (deg : ∀ t < L, weight k (e i t) ≤ D) :
    z.1⁻¹ ^ a * (∏ j ∈ range k, z.2 j ^ p j) =
      ∑ t ∈ range L, (c i t : ℝ) *
        (z.1⁻¹ ^ (a+1) * ∏ j ∈ range k, z.2 j ^ nextExp D B i p (e i t) j) := by
  have split : (∏ j ∈ range k, z.2 j ^ p j) =
      (∏ j ∈ range k, z.2 j ^ rest D i p j) * z.2 i ^ (D+1) := by
    conv => lhs; rw [rest_add D i p hp]
    simp only [pow_add,prod_mul_distrib]
    congr 1
    rw [prod_eq_single_of_mem i (mem_range.mpr hi)]
    · simp [unit,pow_succ]
    · intro j _ ne
      simp [unit,ne]
  have shift : z.2 i ^ (D+1) = z.1⁻¹ *
      (∑ t ∈ range L, (c i t : ℝ) * ∏ j ∈ range k, z.2 j ^ e i t j) := by
    rw [← hz.2 i hi,inv_mul_cancel_left₀ hz.1.ne']
  rw [split,shift,mul_sum,mul_sum,mul_sum]
  apply sum_congr rfl
  intro t ht
  have tr := (next_weight k D B a i p (e i t) hi hp h (deg t (mem_range.mp ht))).2
  have eq : (∏ j ∈ range k, z.2 j ^ nextExp D B i p (e i t) j) =
      (∏ j ∈ range k, z.2 j ^ rest D i p j) * ∏ j ∈ range k, z.2 j ^ e i t j := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro j hj
    rw [tr j (mem_range.mp hj),pow_add]
  rw [eq,pow_succ]
  ac_rfl

#print axioms term_reduce
end Bridge.Workspace.Rewrite
