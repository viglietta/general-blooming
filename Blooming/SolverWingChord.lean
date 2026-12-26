import SolverWingChain

namespace TriangleTree.Balance.Chain
open Finset
noncomputable section

variable {n a b : ℕ} (C : Chain n)

def intercept (a b : ℕ) :=
  (C.moment a - C.moment b) / (C.speed a - C.speed b)

def chordSlope (a b : ℕ) := C.intercept a b * C.speed a - C.moment a

theorem sums (f : ℕ → ℝ) (ab : a ≤ b) :
    (∑ j ∈ range b, f j) = (∑ j ∈ range a, f j) + ∑ j ∈ Ico a b, f j :=
  (sum_range_add_sum_Ico _ ab).symm

theorem intercept_mean (ab : a ≤ b) : C.intercept a b =
    (∑ i ∈ Ico a b, C.w i * C.line i) / ∑ i ∈ Ico a b, C.w i := by
  have d : C.speed a - C.speed b = (∑ i ∈ Ico a b, C.w i) / 1001 := by
    rw [speed,speed,sums C.w ab]
    ring
  have e : C.moment a - C.moment b = (∑ i ∈ Ico a b, C.w i * C.line i) / 1001 := by
    rw [moment,moment,sums (fun i => C.w i * C.line i) ab]
    ring
  rw [intercept,e,d,div_div_div_cancel_right₀ (by norm_num : (1001:ℝ) ≠ 0)]

theorem unique {A B : ℝ} (lt : a < b) (le : b ≤ n)
    (l : A - B * C.time a = C.place a) (r : A - B * C.time b = C.place b) :
    A = C.intercept a b := by
  unfold time place at l r
  have pa := (C.pos (lt.le.trans le)).ne'
  have pb := (C.pos le).ne'
  field_simp at l r
  rw [intercept,eq_div_iff (sub_pos.mpr (C.decreasing lt le)).ne']
  linarith only [l,r]

theorem chord (lt : a < b) (le : b ≤ n) :
    C.intercept a b - C.chordSlope a b * C.time a = C.place a ∧
    C.intercept a b - C.chordSlope a b * C.time b = C.place b := by
  have l := (C.pos (lt.le.trans le)).ne'
  have r := (C.pos le).ne'
  have e : C.intercept a b * (C.speed a - C.speed b) = C.moment a - C.moment b :=
    div_mul_cancel₀ _ (sub_pos.mpr (C.decreasing lt le)).ne'
  unfold place time chordSlope
  constructor
  · field_simp
    ring
  · field_simp
    linarith only [e]

#print axioms intercept_mean
#print axioms chord
#print axioms unique
end
end TriangleTree.Balance.Chain
