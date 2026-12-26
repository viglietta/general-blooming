import CornerJoin

noncomputable section
namespace FiniteDrawing.Pivot
open Finset
variable {ι : Type*} [Fintype ι] (a b : ι → ℝ)

def feasible (t : ℝ) := ∀ i, 0 ≤ a i * t + b i
def cut (i : ι) := -(b i) / a i

theorem lower (l : ∃ i, 0 < a i) {t : ℝ} (h : feasible a b t) :
    ∃ i, 0 < a i ∧ cut a b i ≤ t ∧ feasible a b (cut a b i) := by
  classical
  obtain ⟨j,hj⟩ := l
  obtain ⟨i,hi,H⟩ := exists_max_image (univ.filter fun k => 0 < a k) (cut a b)
    ⟨j,by simp [hj]⟩
  have pos := (mem_filter.mp hi).2
  have le : cut a b i ≤ t := (div_le_iff₀ pos).mpr (by linarith [h i])
  refine ⟨i,pos,le,fun k => ?_⟩
  rcases lt_or_ge 0 (a k) with hk|hk
  · have r := (div_le_iff₀ hk).mp (H k (by simp [hk]))
    linarith
  · linarith [h k,mul_le_mul_of_nonpos_left le hk]

theorem upper (u : ∃ i, a i < 0) {t : ℝ} (h : feasible a b t) :
    ∃ i, a i < 0 ∧ t ≤ cut a b i ∧ feasible a b (cut a b i) := by
  classical
  obtain ⟨j,hj⟩ := u
  obtain ⟨i,hi,H⟩ := exists_min_image (univ.filter fun k => a k < 0) (cut a b)
    ⟨j,by simp [hj]⟩
  have neg := (mem_filter.mp hi).2
  have le : t ≤ cut a b i := (le_div_iff_of_neg neg).mpr (by linarith [h i])
  refine ⟨i,neg,le,fun k => ?_⟩
  rcases lt_or_ge (a k) 0 with hk|hk
  · have r := (le_div_iff_of_neg hk).mp (H k (by simp [hk]))
    linarith
  · linarith [h k,mul_le_mul_of_nonneg_left le hk]

def update (i : ι) (c d : ℝ) := a i * (a i * d - b i * c)

omit [Fintype ι] in
theorem scale (i : ι) (h : a i ≠ 0) (c d : ℝ) :
    update a b i c d = (a i)^2 * (c * cut a b i + d) := by
  unfold update cut
  field_simp
  ring

theorem eliminate (l : ∃ i, 0 < a i) (u : ∃ i, a i < 0) (c d : ℝ) :
    (∃ t, feasible a b t ∧ c * t + d < 0) ↔
    ∃ i, a i ≠ 0 ∧ (∀ j, 0 ≤ update a b i (a j) (b j)) ∧ update a b i c d < 0 := by
  have test (i : ι) (hi : a i ≠ 0) :
      ((∀ j, 0 ≤ update a b i (a j) (b j)) ∧ update a b i c d < 0) ↔
      feasible a b (cut a b i) ∧ c * cut a b i + d < 0 := by
    have p := sq_pos_of_ne_zero hi
    simp only [feasible,scale a b i hi,← not_le,mul_nonneg_iff_of_pos_left p]
  constructor
  · rintro ⟨t,h,hneg⟩
    rcases le_total 0 c with hc|hc
    · obtain ⟨i,hi,ht,hh⟩ := lower a b l h
      exact ⟨i,hi.ne',(test i hi.ne').mpr ⟨hh,by
        linarith [mul_le_mul_of_nonneg_left ht hc]⟩⟩
    · obtain ⟨i,hi,ht,hh⟩ := upper a b u h
      exact ⟨i,hi.ne,(test i hi.ne).mpr ⟨hh,by
        linarith [mul_le_mul_of_nonpos_left ht hc]⟩⟩
  · rintro ⟨i,hi,h⟩
    exact ⟨cut a b i,(test i hi).mp h⟩

#print axioms eliminate
end FiniteDrawing.Pivot
