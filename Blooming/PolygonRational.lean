import PolygonLeaves

noncomputable section
namespace SaddlePolygon

def RatVal (x : ℝ) := ∃ q : ℚ, (q : ℝ) = x
def RatPt (x : Point) := RatVal x.1 ∧ RatVal x.2
def RatLine (x : Line) := RatVal x.m ∧ RatVal x.b

namespace RatVal
variable {x y : ℝ}
theorem natural (n : ℕ) : RatVal n := ⟨n,by simp⟩
theorem int (n : ℤ) : RatVal n := ⟨n,by simp⟩
theorem zero : RatVal 0 := ⟨0,by simp⟩
theorem one : RatVal 1 := ⟨1,by simp⟩
theorem numeral (n : ℕ) [n.AtLeastTwo] : RatVal (OfNat.ofNat n) := ⟨n,by simp; rfl⟩
theorem plus (a : RatVal x) (b : RatVal y) : RatVal (x+y) := by
  obtain ⟨r,rfl⟩ := a
  obtain ⟨s,rfl⟩ := b
  exact ⟨r+s,by simp⟩
theorem minus (a : RatVal x) (b : RatVal y) : RatVal (x-y) := by
  obtain ⟨r,rfl⟩ := a
  obtain ⟨s,rfl⟩ := b
  exact ⟨r-s,by simp⟩
theorem neg (a : RatVal x) : RatVal (-x) := by
  obtain ⟨r,rfl⟩ := a
  exact ⟨-r,by simp⟩
theorem mul (a : RatVal x) (b : RatVal y) : RatVal (x*y) := by
  obtain ⟨r,rfl⟩ := a
  obtain ⟨s,rfl⟩ := b
  exact ⟨r*s,by simp⟩
theorem div (a : RatVal x) (b : RatVal y) : RatVal (x/y) := by
  obtain ⟨r,rfl⟩ := a
  obtain ⟨s,rfl⟩ := b
  exact ⟨r/s,by simp⟩
theorem power (a : RatVal x) (n : ℕ) : RatVal (x^n) := by
  obtain ⟨r,rfl⟩ := a
  exact ⟨r^n,by simp⟩
end RatVal

macro "polyRat" : tactic =>
  `(tactic| repeat' first
      | assumption
      | exact RatVal.zero
      | exact RatVal.one
      | apply RatVal.numeral
      | apply RatVal.natural
      | apply RatVal.int
      | apply RatVal.minus
      | apply RatVal.div
      | apply RatVal.neg
      | apply RatVal.power
      | apply RatVal.plus
      | apply RatVal.mul)

variable {I : Type} [Finite I] {f : I → Line} {i : I} {s M E x : ℝ}

theorem break_at (he : endpoint M f i x) :
    x = 0 ∨ x = M ∨ ∃ j, (f i).m ≠ (f j).m ∧
      x = ((f j).b-(f i).b)/((f i).m-(f j).m) := by
  have hx : x ∈ active M f i := he.elim And.left And.left
  by_contra! bad
  obtain ⟨h0,hM,eq⟩ := bad
  let O : Set ℝ := {u | 0 < u ∧ u < M ∧
    ∀ j, (f i).m = (f j).m ∨ (f j).atX u < (f i).atX u}
  have op : IsOpen O := by
    simp only [O,Set.ofPred_and,Set.ofPred_forall]
    apply IsOpen.inter (isOpen_lt continuous_const continuous_id)
    apply IsOpen.inter (isOpen_lt continuous_id continuous_const)
    apply isOpen_iInter_of_finite
    intro j
    by_cases h : (f i).m = (f j).m
    · simp [h]
    · simp only [h,false_or]
      exact isOpen_lt (by unfold Line.atX; fun_prop) (by unfold Line.atX; fun_prop)
  have interior : x ∈ O := by
    refine ⟨lt_of_le_of_ne hx.1.1 h0.symm,lt_of_le_of_ne hx.1.2 hM,?_⟩
    intro j
    by_cases h : (f i).m = (f j).m
    · exact Or.inl h
    apply Or.inr
    apply lt_of_le_of_ne (hx.2 j)
    intro e
    apply eq j h
    rw [eq_div_iff (sub_ne_zero.mpr h)]
    unfold Line.atX at e
    linarith
  have sub : O ⊆ active M f i := by
    rintro t ⟨lo,hi,h⟩
    refine ⟨⟨lo.le,hi.le⟩,?_⟩
    intro j
    rcases h j with same|lt
    · have hj := hx.2 j
      unfold Line.atX at hj ⊢
      rw [same] at hj ⊢
      linarith
    · exact lt.le
  obtain ⟨ε,pos,ball⟩ := Metric.isOpen_iff.mp op x interior
  rcases he with least|greatest
  · have m : x-ε/2 ∈ O := by
      apply ball
      rw [Metric.mem_ball,Real.dist_eq,show x-ε/2-x = -(ε/2) by ring,
        abs_neg,abs_of_pos (half_pos pos)]
      linarith
    linarith [least.2 (sub m)]
  · have m : x+ε/2 ∈ O := by
      apply ball
      rw [Metric.mem_ball,Real.dist_eq,add_sub_cancel_left,abs_of_pos (half_pos pos)]
      linarith
    linarith [greatest.2 (sub m)]

theorem rational_listing (hs : RatVal s) (hm : RatVal M) (he : RatVal E)
    (hf : ∀ i, RatLine (f i)) {v : Point} (hv : Listed s M E f v) : RatPt v := by
  rcases hv with rfl|rfl|⟨i,x,hx,rfl⟩
  · exact ⟨RatVal.zero,hs.mul he⟩
  · exact ⟨hm,hs.mul he⟩
  have q : RatVal x := by
    rcases break_at hx with rfl|rfl|⟨j,_,rfl⟩
    · exact RatVal.zero
    · exact hm
    · exact ((hf j).2.minus (hf i).2).div ((hf i).1.minus (hf j).1)
  exact ⟨q,hs.mul (((hf i).1.mul q).plus (hf i).2)⟩

omit [Finite I] in
theorem rational_end {c : ℝ} {g : Line} (hc : RatVal c) (hg : RatLine g) {v : Point}
    (hv : v ∈ Set.range (ends c g)) : RatPt v := by
  obtain ⟨b,rfl⟩ := hv
  obtain ⟨a,d⟩ := hg
  cases b <;> simp only [ends,Bool.false_eq_true,ite_false,ite_true,RatPt,Line.graph,Line.atX] <;>
    constructor <;> polyRat

#print axioms SaddlePolygon.break_at

end SaddlePolygon
