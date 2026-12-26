import KinematicRoot

noncomputable section
namespace SaddleKin
namespace Chain

variable {n T : ℝ} (s : Chain n T) {i j : ℕ}

def onHinge (i : ℕ) (p : ℝ × ℝ) :=
  p.1 = s.F i p.2 ∧ |p.2 - center n T i| ≤ 1/2

def side (i : ℕ) : Set (ℝ × ℝ) := {p | p.1 < s.F i p.2 ∨ s.onHinge i p}

theorem side_convex (i : ℕ) : Convex ℝ (s.side i) := by
  intro p hp q hq a b ha hb hab
  rcases ha.eq_or_lt with ha | ha
  · subst a
    simp at hab
    simpa [hab] using hq
  rcases hb.eq_or_lt with hb | hb
  · subst b
    simp at hab
    simpa [hab] using hp
  have ef : s.F i (a*p.2+b*q.2) = a*s.F i p.2 + b*s.F i q.2 := by
    unfold F line
    linarith [congrArg (· * s.I i) hab]
  change a*p.1+b*q.1 < s.F i (a*p.2+b*q.2) ∨
    (a*p.1+b*q.1 = s.F i (a*p.2+b*q.2) ∧ |a*p.2+b*q.2-center n T i| ≤ 1/2)
  rw [ef]
  rcases hp with h | ⟨h,h'⟩ <;> rcases hq with e | ⟨e,e'⟩
  · exact Or.inl (add_lt_add (mul_lt_mul_of_pos_left h ha) (mul_lt_mul_of_pos_left e hb))
  · rw [e]
    exact Or.inl (by linarith [mul_lt_mul_of_pos_left h ha])
  · rw [h]
    exact Or.inl (by linarith [mul_lt_mul_of_pos_left e hb])
  · refine Or.inr ⟨by rw [h,e], ?_⟩
    have aux := congrArg (· * center n T i) hab
    rw [abs_le]
    constructor <;> linarith [mul_le_mul_of_nonneg_left (abs_le.mp h').1 ha.le,
      mul_le_mul_of_nonneg_left (abs_le.mp e').1 hb.le,
      mul_le_mul_of_nonneg_left (abs_le.mp h').2 ha.le,
      mul_le_mul_of_nonneg_left (abs_le.mp e').2 hb.le]

def mounted (count : ℕ) : Set (ℝ × ℝ) :=
  {p | ∃ j : ℕ, 1 ≤ j ∧ j ≤ count ∧ s.onHinge j p}

def front (count : ℕ) (extra : Set (ℝ × ℝ)) :=
  convexHull ℝ (s.mounted count ∪ extra)

theorem exposed {count : ℕ} {extra : Set (ℝ × ℝ)}
    (hi : 1 ≤ i) (hic : i ≤ count) (hcount : (count:ℝ) ≤ n)
    (inside : ∀ p ∈ extra, p.1 < s.F i p.2) :
    (∀ p ∈ s.front count extra, p.1 ≤ s.F i p.2) ∧
    {p ∈ s.front count extra | p.1 = s.F i p.2} = {p | s.onHinge i p} := by
  have hs : s.front count extra ⊆ s.side i := by
    apply convexHull_min _ (s.side_convex i)
    rintro p (⟨j,hj,hjc,h⟩ | h)
    · by_cases eq : j = i
      · subst j
        exact Or.inr h
      · have hv : 0 < margin n := by have := s.npos; unfold margin; positivity
        have a := s.unique_min hj hi (Ne.symm eq)
          ((Nat.cast_le.mpr hjc).trans hcount) ((Nat.cast_le.mpr hic).trans hcount) h.2
        exact Or.inl (by linarith [h.1])
    · exact Or.inl (inside p h)
  constructor
  · intro p hp
    rcases hs hp with h | h
    · exact h.le
    · exact h.1.le
  · ext p
    constructor
    · rintro ⟨hp,e⟩
      exact (hs hp).resolve_left (not_lt_of_ge e.ge)
    · intro hp
      exact ⟨subset_convexHull ℝ _ (Or.inl ⟨i,hi,hic,hp⟩), hp.1⟩

theorem opposite {p : ℝ × ℝ} (hI : 0 ≤ s.I i) (hA : 0 ≤ s.A i)
    (hA' : s.A i ≤ 1) (hn : 1 ≤ n) (ht : 7*n ≤ T)
    (hx : p.1 ≤ -T+1/2) (hy : |p.2| ≤ 6*n) : p.1 < s.F i p.2 := by
  unfold F line
  nlinarith [mul_le_mul_of_nonneg_left (abs_le.mp hy).1 hA,
    mul_le_mul_of_nonneg_right hA' (show 0 ≤ n by linarith)]

end Chain
end SaddleKin
