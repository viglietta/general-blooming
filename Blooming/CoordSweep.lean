import CornerJoin

noncomputable section
namespace FiniteDrawing.Sweep
open Set
variable {ι : Type} (a b : ι → ℝ)

def tag (z : ℝ) : Prop × Prop := (z < 0, z = 0)

def signs (t : ℝ) (j : ι) := tag (a j * t + b j)

def leftmost (j : ι) := if a j = 0 then tag (b j) else tag (-a j)

def det (i j : ι) := a i * b j - a j * b i

def atZero (i j : ι) := tag (a i * det a b i j)

def justAfter (i j : ι) :=
  if det a b i j = 0 then tag (a j) else atZero a b i j

private def root (i : ι) := -b i / a i

private theorem scaled {u : ℝ} (h : 0 < u) (z : ℝ) : tag (u*z) = tag z := by
  have neg : u*z < 0 ↔ z < 0 := ⟨fun hz => lt_of_not_ge fun hz' =>
    hz.not_ge (mul_nonneg h.le hz'),mul_neg_of_pos_of_neg h⟩
  simp only [tag,neg,mul_eq_zero,h.ne',false_or]

private theorem root_eq {i : ι} (h : a i ≠ 0) :
    a i * root a b i = -b i := mul_div_cancel₀ _ h

private theorem below {j : ι} (hj : a j ≠ 0) {t : ℝ} (ht : t < root a b j) :
    signs a b t j = tag (-a j) := by
  rw [signs,← scaled (sub_pos.mpr ht) (-a j)]
  congr 1
  linear_combination root_eq a b hj

private theorem above {j : ι} (hj : a j ≠ 0) {t : ℝ} (ht : root a b j < t) :
    signs a b t j = tag (a j) := by
  rw [signs,← scaled (sub_pos.mpr ht) (a j)]
  congr 1
  linear_combination root_eq a b hj

private theorem determinant {i : ι} (hi : a i ≠ 0) (j : ι) :
    det a b i j = a i * (a j * root a b i + b j) := by
  unfold det
  linear_combination -a j * root_eq a b hi

private theorem at_root {i : ι} (hi : a i ≠ 0) :
    signs a b (root a b i) = atZero a b i := by
  funext j
  rw [signs,atZero,determinant a b hi,← mul_assoc,← sq,scaled (sq_pos_of_ne_zero hi)]

private def zeros : Set ℝ := root a b '' {i | a i ≠ 0}

private theorem zero_mem {j : ι} (hj : a j ≠ 0) : root a b j ∈ zeros a b :=
  ⟨j,hj,rfl⟩

private theorem before_all {t : ℝ} (ht : ∀ u ∈ zeros a b, t < u) :
    signs a b t = leftmost a b := by
  funext j
  by_cases hj : a j = 0
  · simp [signs,leftmost,hj]
  rw [leftmost,ite_eq_right hj]
  exact below a b hj (ht _ (zero_mem a b hj))

private theorem after_root {i : ι} (hi : a i ≠ 0) {t : ℝ} (ht : root a b i < t)
    (gap : ∀ u ∈ zeros a b, root a b i < u → t < u) :
    signs a b t = justAfter a b i := by
  funext j
  rw [justAfter,← at_root a b hi,determinant a b hi j]
  split
  · rename_i hz
    simp only [mul_eq_zero,hi,false_or] at hz
    rw [signs,← scaled (sub_pos.mpr ht) (a j)]
    congr 1
    linear_combination hz
  · rename_i hz
    simp only [mul_eq_zero,hi,false_or] at hz
    by_cases hj : a j = 0
    · simp [signs,hj]
    rcases lt_trichotomy (root a b i) (root a b j) with h|h|h
    · rw [below a b hj h,below a b hj (gap _ (zero_mem a b hj) h)]
    · exact (hz (by rw [h,root_eq a b hj,neg_add_cancel])).elim
    · rw [above a b hj h,above a b hj (h.trans ht)]

variable [Finite ι]

private theorem finite_zeros : (zeros a b).Finite := (Set.toFinite _).image _

private theorem real_leftmost : ∃ t, signs a b t = leftmost a b := by
  by_cases h : (zeros a b).Nonempty
  · obtain ⟨m,_,least⟩ := (finite_zeros a b).isCompact.exists_isMinOn h continuous_id.continuousOn
    exact ⟨m-1,before_all a b (fun u hu => lt_of_lt_of_le (sub_lt_self _ zero_lt_one) (least hu))⟩
  exact ⟨0,before_all a b (fun u hu => (h ⟨u,hu⟩).elim)⟩

private theorem real_after {i : ι} (hi : a i ≠ 0) :
    ∃ t, signs a b t = justAfter a b i := by
  let W := zeros a b ∩ Ioi (root a b i)
  have fin : W.Finite := (finite_zeros a b).inter_of_left _
  by_cases h : W.Nonempty
  · obtain ⟨m,hm,least⟩ := fin.isCompact.exists_isMinOn h continuous_id.continuousOn
    obtain ⟨t,ht,ht'⟩ := exists_between (show root a b i < m from hm.2)
    exact ⟨t,after_root a b hi ht (fun u hu h' => ht'.trans_le (least ⟨hu,h'⟩))⟩
  exact ⟨root a b i + 1,after_root a b hi (lt_add_one _) (fun u hu h' =>
    (h ⟨u,hu,h'⟩).elim)⟩

theorem eliminate (P : (ι → Prop × Prop) → Prop) :
    (∃ t : ℝ, P (signs a b t)) ↔
      P (leftmost a b) ∨ ∃ i, a i ≠ 0 ∧ (P (atZero a b i) ∨ P (justAfter a b i)) := by
  constructor
  · rintro ⟨t,ht⟩
    let W := zeros a b ∩ Iic t
    have fin : W.Finite := (finite_zeros a b).inter_of_left _
    by_cases h : W.Nonempty
    · obtain ⟨m,hm,greatest⟩ := fin.isCompact.exists_isMaxOn h continuous_id.continuousOn
      obtain ⟨⟨i,hi,rfl⟩,hm⟩ := hm
      refine Or.inr ⟨i,hi,?_⟩
      rcases lt_or_eq_of_le (show root a b i ≤ t from hm) with hl|he
      · have gap : ∀ u ∈ zeros a b, root a b i < u → t < u :=
          fun u hu h' => lt_of_not_ge (fun H => h'.not_ge (greatest ⟨hu,H⟩))
        exact Or.inr (after_root a b hi hl gap ▸ ht)
      · rw [← he,at_root a b hi] at ht
        exact Or.inl ht
    · have first : ∀ u ∈ zeros a b, t < u :=
        fun u hu => lt_of_not_ge (fun H => h ⟨u,hu,H⟩)
      exact Or.inl (before_all a b first ▸ ht)
  · rintro (h|⟨i,hi,h|h⟩)
    · obtain ⟨t,ht⟩ := real_leftmost a b
      exact ⟨t,ht.symm ▸ h⟩
    · exact ⟨root a b i,(at_root a b hi).symm ▸ h⟩
    · obtain ⟨t,ht⟩ := real_after a b hi
      exact ⟨t,ht.symm ▸ h⟩

#print axioms eliminate
end FiniteDrawing.Sweep
