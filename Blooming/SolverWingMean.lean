import AcyclicStress

namespace TriangleTree.Balance
open SaddleMount.AcyclicStress Finset
noncomputable section

structure Stations (X : Type) where
  atX : X → ℝ
  w : X → ℝ
  pos : ∀ x, 0 < w x

namespace Stations
variable {X : Type} [DecidableEq X] (A : Stations X) (S : Finset X)

def mass := ∑ i ∈ S, A.w i
def mean := (∑ i ∈ S, A.w i * A.atX i) / A.mass S
def axis (i : X) := if i ∈ S then A.mean S - A.atX i else 0

omit [DecidableEq X] in
theorem positive (ne : S.Nonempty) : 0 < A.mass S :=
  sum_pos (fun i _ => A.pos i) ne

omit [DecidableEq X] in
theorem moment (ne : S.Nonempty) :
    A.mass S * A.mean S = ∑ i ∈ S, A.w i * A.atX i := by
  rw [mean,mul_div_cancel₀ _ (A.positive S ne).ne']

theorem centered (ne : S.Nonempty) :
    ∑ i ∈ S, A.w i * A.axis S i = 0 := by
  calc
    _ = ∑ i ∈ S, A.w i * (A.mean S - A.atX i) :=
      sum_congr rfl (fun i hi => by rw [axis,ite_eq_left hi])
    _ = 0 := by
      simp only [mul_sub,sum_sub_distrib,← sum_mul]
      exact sub_eq_zero.mpr (A.moment S ne)

omit [DecidableEq X] in
theorem lower (ne : S.Nonempty) {t : ℝ} (h : ∀ i ∈ S, t ≤ A.atX i) :
    t ≤ A.mean S := by
  apply le_of_mul_le_mul_left _ (A.positive S ne)
  rw [A.moment S ne]
  unfold mass
  rw [sum_mul]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (A.pos i).le

omit [DecidableEq X] in
theorem upper (ne : S.Nonempty) {t : ℝ} (h : ∀ i ∈ S, A.atX i ≤ t) :
    A.mean S ≤ t := by
  apply le_of_mul_le_mul_left _ (A.positive S ne)
  rw [A.moment S ne]
  unfold mass
  rw [sum_mul]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (A.pos i).le

omit [DecidableEq X] in
theorem gap (U : Finset X) (l : S.Nonempty) (r : U.Nonempty)
    (sep : ∀ i ∈ S, ∀ j ∈ U, A.atX i + 1 ≤ A.atX j) :
    1 ≤ A.mean U - A.mean S := by
  apply le_sub_iff_add_le.mpr
  apply A.lower U r
  intro j hj
  rw [add_comm]
  exact le_sub_iff_add_le.mp (A.upper S l (fun i hi => le_sub_iff_add_le.mpr (sep i hi j hj)))

#print axioms centered
#print axioms gap
end Stations
end
end TriangleTree.Balance
