import SolverTriangularFixed
import SolverScaleOdd

namespace Bridge.Workspace.Triangular.Fixed
open Rewrite Finset
noncomputable section

def radix (k H : ℕ) := 2*((k+1)*(H+1))+1

def limit (k H : ℕ) := radix k H ^ k
def wgt (k H i : ℕ) := min (limit k H) (radix k H ^ i)

def raiseExp (k H : ℕ) (d : ℕ → ℕ) (e : Powers) (i t j : ℕ) :=
  unit i (limit k H + 1 - d i * wgt k H i) j + e i t j * wgt k H j

structure TriangularShape (k H L : ℕ) (d : ℕ → ℕ) (e : Powers) : Prop where
  head : ∀ i < k, d i ≤ H
  lower : ∀ i < k, ∀ t < L, e i t i < d i
  prior : ∀ i < k, ∀ t < L, ∀ j < i, e i t j ≤ H
  later : ∀ i < k, ∀ t < L, ∀ j, i < j → j < k → e i t j = 0

def Satisfies (k L : ℕ) (d : ℕ → ℕ) (e : Powers) (c : Coefs) (z : ℕ → ℝ) :=
  ∀ i < k, z i ^ d i = ∑ t ∈ range L, (c i t : ℝ) * mon k z (e i t)

theorem base_pos (k H : ℕ) : 0 < radix k H := Nat.succ_pos _

theorem wgt_eq {k i : ℕ} (H : ℕ) (hi : i ≤ k) :
    wgt k H i = radix k H ^ i :=
  min_eq_right (Nat.pow_le_pow_right (base_pos _ _) hi)

variable {k H L : ℕ} {d : ℕ → ℕ} {e : Powers}

theorem TriangularShape.head_le (h : TriangularShape k H L d e) {i : ℕ} (hi : i < k) :
    d i * wgt k H i ≤ limit k H := by
  have b : H ≤ radix k H := by unfold radix; nlinarith
  rw [wgt_eq H hi.le]
  exact (Nat.mul_le_mul_right _ ((h.head i hi).trans b)).trans (by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (base_pos _ _) hi)

theorem TriangularShape.prefix_lt (h : TriangularShape k H L d e)
    {i t : ℕ} (hi : i < k) (ht : t < L) :
    (∑ j ∈ range i, e i t j * wgt k H j) < wgt k H i := by
  cases i with
  | zero => simp [wgt_eq H (Nat.zero_le k)]
  | succ i =>
    have bound (j) (hj : j ∈ range (i+1)) :
        e (i+1) t j * wgt k H j ≤ H * radix k H ^ i :=
      Nat.mul_le_mul (h.prior _ hi t ht j (mem_range.mp hj)) (by
        rw [wgt_eq (k:=k) (i:=j) H (by have := mem_range.mp hj; omega)]
        exact Nat.pow_le_pow_right (base_pos _ _) (Nat.le_of_lt_succ (mem_range.mp hj)))
    refine lt_of_le_of_lt (sum_le_sum bound) ?_
    rw [sum_const,card_range,smul_eq_mul,← Nat.mul_assoc,wgt_eq H hi.le,pow_succ']
    apply Nat.mul_lt_mul_of_pos_right _ (pow_pos (base_pos k H) i)
    exact (Nat.mul_le_mul_right _ hi.le).trans_lt (by unfold radix; nlinarith)

theorem TriangularShape.bound (h : TriangularShape k H L d e) :
    ∀ i < k, ∀ t < L, weight k (raiseExp k H d e i t) ≤ limit k H := by
  intro i hi t ht
  have vanish : (∑ j ∈ range (i+1), e i t j * wgt k H j) =
      ∑ j ∈ range k, e i t j * wgt k H j := by
    apply sum_subset (range_mono hi)
    intro j hj low
    rw [h.later i hi t ht j (Nat.lt_of_not_ge (fun g => low
      (mem_range.mpr (Nat.lt_succ_of_le g)))) (mem_range.mp hj),zero_mul]
  have small := h.prefix_lt hi ht
  have hiw := h.head_le hi
  have lt : (∑ j ∈ range i, e i t j * wgt k H j) + e i t i * wgt k H i <
      d i * wgt k H i := by
    have a := Nat.mul_le_mul_right (wgt k H i) (Nat.succ_le_of_lt (h.lower i hi t ht))
    rw [Nat.succ_mul] at a
    omega
  simp only [weight,raiseExp,sum_add_distrib,← vanish]
  have un (r : ℕ) : (∑ j ∈ range k, unit i r j) = r := by simp [unit,hi]
  rw [un,sum_range_succ]
  omega

theorem TriangularShape.lift (h : TriangularShape k H L d e)
    {c : Coefs} {z : ℕ → ℝ} (sol : Satisfies k L d e c z) :
    ∃ v : ℕ → ℝ, System k (limit k H) L (raiseExp k H d e) c (1,v) ∧
      ∀ j < k, v j ^ wgt k H j = z j := by
  have root (i : ℕ) : ∃ r : ℝ, r ^ wgt k H i = z i := by
    have odd : Odd (radix k H) := ⟨(k+1)*(H+1),rfl⟩
    have choose (j : ℕ) : ∃ r : ℝ, r ^ radix k H ^ j = z i := by
      obtain ⟨t,ht⟩ := odd.pow (n:=j)
      rw [ht]
      exact Scale.odd_surj t _
    unfold wgt limit
    rcases le_total (radix k H ^ k) (radix k H ^ i) with l|l
    · rw [min_eq_left l]; exact choose k
    · rw [min_eq_right l]; exact choose i
  choose v hv using root
  refine ⟨v,⟨one_pos,?_⟩,fun j _ => hv j⟩
  intro i hi
  let r := limit k H + 1 - d i * wgt k H i
  have un : (∏ j ∈ range k, v j ^ unit i r j) = v i ^ r := by
    rw [prod_eq_single_of_mem i (mem_range.mpr hi)]
    · simp [unit]
    · exact fun j _ ne => by simp [unit,ne]
  have base : v i ^ (limit k H + 1) = v i ^ r * z i ^ d i := by
    rw [← hv i,← pow_mul,← pow_add,Nat.mul_comm (wgt k H i),Nat.sub_add_cancel
      (Nat.le_succ_of_le (h.head_le hi))]
  change (1 : ℝ) * v i ^ (limit k H + 1) = _
  rw [one_mul,base,sol i hi,mul_sum]
  refine sum_congr rfl fun t _ => ?_
  have sub : (∏ j ∈ range k, v j ^ raiseExp k H d e i t j) =
      v i ^ r * mon k z (e i t) := by
    simp only [raiseExp,pow_add,prod_mul_distrib]
    rw [un]
    exact congrArg (v i ^ r * ·) (prod_congr rfl fun j _ => by
      rw [Nat.mul_comm,pow_mul,hv])
  change v i ^ r * ((c i t : ℝ) * mon k z (e i t)) =
    (c i t : ℝ) * ∏ j ∈ range k, v j ^ raiseExp k H d e i t j
  rw [sub,mul_left_comm]

#print axioms TriangularShape.bound
#print axioms TriangularShape.lift
end
end Bridge.Workspace.Triangular.Fixed
