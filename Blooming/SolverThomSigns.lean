import SolverThomSlope

namespace FiniteDrawing.FiniteZero.Thom
open Set
noncomputable section

def sign (x : ℝ) : ℕ := if x < 0 then 0 else if x = 0 then 1 else 2

theorem sign_cases {x y : ℝ} (e : sign x = sign y) :
    (x < 0 ∧ y < 0) ∨ (x = 0 ∧ y = 0) ∨ (0 < x ∧ 0 < y) := by
  unfold sign at e
  split_ifs at e <;> first | contradiction | tauto |
    (right; right; constructor <;> exact lt_of_le_of_ne (le_of_not_gt (by assumption))
      (Ne.symm (by assumption)))

private theorem between {a b : ℝ} {v : ℝ → ℝ} (lt : a < b)
    (e : sign (v a) = sign (v b)) (mono : StrictMonoOn v (Icc a b) ∨ StrictAntiOn v (Icc a b)) :
    (∀ x ∈ Icc a b, v x < 0) ∨ (∀ x ∈ Icc a b, 0 < v x) := by
  have ha := left_mem_Icc.mpr lt.le
  have hb := right_mem_Icc.mpr lt.le
  rcases sign_cases e with h|h|h
  · left
    intro x hx
    rcases mono with m|m
    · exact (m.monotoneOn hx hb hx.2).trans_lt h.2
    · exact (m.antitoneOn ha hx hx.1).trans_lt h.1
  · have eq : v a = v b := h.1.trans h.2.symm
    rcases mono with m|m
    · exact ((m ha hb lt).ne eq).elim
    · exact ((m ha hb lt).ne eq.symm).elim
  · right
    intro x hx
    rcases mono with m|m
    · exact h.1.trans_le (m.monotoneOn ha hx hx.1)
    · exact h.2.trans_le (m.antitoneOn hx hb hx.2)

private theorem constant {d : ℕ} {f : ℕ → ℝ} (h : ∀ i ≤ d, diff f i = 0) (x : ℝ) :
    value (d+1) f x = f 0 := by
  unfold value
  rw [Finset.sum_range_succ',pow_zero,mul_one,Finset.sum_eq_zero,zero_add]
  intro i hi
  have a := h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have nz : ((i+1 : ℕ) : ℝ) ≠ 0 := by positivity
  have eq : f (i+1) = 0 := (mul_eq_zero.mp a).resolve_right nz
  rw [eq,zero_mul]

private theorem strict_constant {d : ℕ} {f : ℕ → ℝ} {a b : ℝ}
    (nz : ∃ i ≤ d, f i ≠ 0) (eq : ∀ x, value d f x = f 0)
    (z : ∀ i ≤ d, i ≠ 0 → f i = 0) :
    (∀ x ∈ Icc a b, value d f x < 0) ∨ (∀ x ∈ Icc a b, 0 < value d f x) := by
  obtain ⟨i,h,ne⟩ := nz
  have ie : i = 0 := by_contra fun e => ne (z _ h e)
  subst i
  rcases lt_or_gt_of_ne ne with l|l
  · exact Or.inl fun x _ => (eq x).trans_lt l
  · exact Or.inr fun x _ => l.trans_eq (eq x).symm

theorem interval {d : ℕ} {f : ℕ → ℝ} {a b : ℝ} (lt : a < b)
    (nz : ∃ i ≤ d, f i ≠ 0)
    (same : ∀ j ≤ d, sign (jet d f j a) = sign (jet d f j b)) :
    (∀ x ∈ Icc a b, value d f x < 0) ∨ (∀ x ∈ Icc a b, 0 < value d f x) := by
  induction d generalizing f with
  | zero => exact strict_constant nz (by intro x; simp [value]) (by intros; omega)
  | succ d ih =>
    by_cases nonconstant : ∃ i ≤ d, diff f i ≠ 0
    · have same' : ∀ j ≤ d, sign (jet d (diff f) j a) = sign (jet d (diff f) j b) := by
        intro j hj
        simpa only [jet_succ] using same (j+1) (Nat.succ_le_succ hj)
      apply between lt (same 0 (Nat.zero_le _))
      rcases ih nonconstant same' with neg|pos
      · right
        intro x hx y hy h
        exact value_decreasing h fun z hz => neg z ⟨hx.1.trans hz.1,hz.2.trans hy.2⟩
      · left
        intro x hx y hy h
        exact value_increasing h fun z hz => pos z ⟨hx.1.trans hz.1,hz.2.trans hy.2⟩
    · push Not at nonconstant
      apply strict_constant nz (constant nonconstant)
      intro i hi ne
      cases i with
      | zero => contradiction
      | succ i =>
        have a := nonconstant i (Nat.le_of_succ_le_succ hi)
        exact (mul_eq_zero.mp a).resolve_right (by positivity)

theorem separate {d : ℕ} {f : ℕ → ℝ} {a b : ℝ} (nz : ∃ i ≤ d, f i ≠ 0)
    (ha : value d f a = 0) (hb : value d f b = 0) (ne : a ≠ b) :
    ∃ j, 1 ≤ j ∧ j ≤ d ∧ sign (jet d f j a) ≠ sign (jet d f j b) := by
  by_contra! h
  have same (j : ℕ) (hj : j ≤ d) : sign (jet d f j a) = sign (jet d f j b) := by
    cases j with
    | zero => rw [jet_zero,ha,hb]
    | succ j => exact h _ (by omega) hj
  rcases lt_or_gt_of_ne ne with lt|lt
  · rcases interval lt nz same with hn|hp
    · exact (hn a (left_mem_Icc.mpr lt.le)).ne ha
    · exact (hp a (left_mem_Icc.mpr lt.le)).ne ha.symm
  · rcases interval lt nz (fun i h => (same i h).symm) with hn|hp
    · exact (hn b (left_mem_Icc.mpr lt.le)).ne hb
    · exact (hp b (left_mem_Icc.mpr lt.le)).ne hb.symm

end
#print axioms interval
#print axioms separate
end FiniteDrawing.FiniteZero.Thom
