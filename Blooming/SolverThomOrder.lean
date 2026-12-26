import SolverSignedReal
import SolverThomRead

namespace FiniteDrawing.FiniteZero.Thom
open Set Finset
open scoped Classical
noncomputable section

def Before (d : ℕ) (a b : ℕ → ℤ) : Prop :=
  ∃ j < d, (∀ k, j < k → k ≤ d → a k = b k) ∧
    ((a (j+1) = 1 ∧ a j < b j) ∨ (a (j+1) = -1 ∧ b j < a j))

def signs (d : ℕ) (f : ℕ → ℝ) (x : ℝ) (j : ℕ) : ℤ := signed (jet d f j x)

variable {d : ℕ} {f : ℕ → ℝ} {x y : ℝ} {a b : ℕ → ℤ}

theorem Before.asymm (ab : Before d a b) (ba : Before d b a) : False := by
  obtain ⟨j,hj,top,orient⟩ := ab
  obtain ⟨k,hk,top',orient'⟩ := ba
  rcases lt_trichotomy j k with lt|rfl|gt
  · have same := top k lt hk.le
    omega
  · have same := top (j+1) (Nat.lt_succ_self j) hj
    omega
  · have same := top' j gt hj.le
    omega

theorem Before.shift (h : Before d (fun j => a (j+1)) (fun j => b (j+1))) :
    Before (d+1) a b := by
  obtain ⟨j,lt,same,dir⟩ := h
  refine ⟨j+1,Nat.succ_lt_succ lt,?_,dir⟩
  intro k lo hi
  cases k with
  | zero => omega
  | succ k => exact same k (by omega) (by omega)

theorem signed_mono (lt : x < y) : signed x ≤ signed y := by
  rw [signed_eq,signed_eq]
  split_ifs <;> norm_num <;> linarith

private theorem diff_live (ne : signed (value (d+1) f x) ≠ signed (value (d+1) f y)) :
    ∃ i ≤ d, diff f i ≠ 0 := by
  by_contra! zero
  have fixed (z : ℝ) : value (d+1) f z = f 0 := by
    unfold value
    rw [sum_range_succ',sum_eq_zero,pow_zero,mul_one,zero_add]
    intro i hi
    have eq := zero i (Nat.le_of_lt_succ (mem_range.mp hi))
    have nz : ((i+1 : ℕ) : ℝ) ≠ 0 := by positivity
    have v := (mul_eq_zero.mp eq).resolve_right nz
    rw [v,zero_mul]
  exact ne (by rw [fixed,fixed])

theorem before_of_different (lt : x < y)
    (different : ∃ j ≤ d, signs d f x j ≠ signs d f y j) :
    Before d (signs d f x) (signs d f y) := by
  induction d generalizing f with
  | zero =>
    obtain ⟨_,le,ne⟩ := different
    simp [Nat.eq_zero_of_le_zero le,signs,jet_zero,value] at ne
  | succ d ih =>
    by_cases higher : ∃ j ≤ d, signs d (diff f) x j ≠ signs d (diff f) y j
    · apply Before.shift
      simpa only [Before,signs,jet_succ] using ih higher
    push Not at higher
    have different0 : signed (value (d+1) f x) ≠ signed (value (d+1) f y) := by
      obtain ⟨j,le,ne⟩ := different
      cases j with
      | zero => exact ne
      | succ j =>
        have eq := higher j (Nat.le_of_succ_le_succ le)
        exact (ne (by simpa only [signs,jet_succ] using eq)).elim
    refine ⟨0,Nat.succ_pos _,?_,?_⟩
    · intro k hk le
      cases k with
      | zero => omega
      | succ k => simpa only [signs,jet_succ] using higher k (Nat.le_of_succ_le_succ le)
    · have same : ∀ j ≤ d, sign (jet d (diff f) j x) = sign (jet d (diff f) j y) :=
        fun j le => (signed_eq_iff _ _).mp (higher _ le)
      simp only [signs,jet_succ,jet_zero]
      rcases interval lt (diff_live different0) same with neg|pos
      · exact .inr ⟨signed_negative (neg x (left_mem_Icc.mpr lt.le)),
          lt_of_le_of_ne (signed_mono (value_decreasing lt neg)) different0.symm⟩
      · exact .inl ⟨signed_pos (pos x (left_mem_Icc.mpr lt.le)),
          lt_of_le_of_ne (signed_mono (value_increasing lt pos)) different0⟩

theorem Before.lt (h : Before d (signs d f x) (signs d f y)) : x < y := by
  rcases lt_trichotomy x y with lt|rfl|gt
  · exact lt
  · exact (h.asymm h).elim
  · apply False.elim
    apply h.asymm
    apply before_of_different gt
    obtain ⟨j,hj,_,dir⟩ := h
    exact ⟨j,hj.le,by omega⟩

theorem order_with_zero (nz : ∃ j ≤ d, f j ≠ 0)
    (hx : value d f x = 0 ∨ x = 0) (hy : value d f y = 0 ∨ y = 0) :
    x < y ↔ Before d (signs d f x) (signs d f y) := by
  refine ⟨fun lt => before_of_different lt ?_,Before.lt⟩
  by_contra! same
  have zero := sign_cases ((signed_eq_iff _ _).mp (same 0 (Nat.zero_le _)))
  rw [jet_zero] at zero
  have both : value d f x = 0 ∧ value d f y = 0 := by
    rcases zero with neg|eq|pos
    · exact (lt.ne ((hx.resolve_left neg.1.ne).trans (hy.resolve_left neg.2.ne).symm)).elim
    · exact eq
    · exact (lt.ne ((hx.resolve_left pos.1.ne').trans (hy.resolve_left pos.2.ne').symm)).elim
  obtain ⟨j,_,le,ne⟩ := separate nz both.1 both.2 lt.ne
  exact ne ((signed_eq_iff _ _).mp (same j le))

theorem root_order (nz : ∃ j ≤ d, f j ≠ 0) (hx : value d f x = 0) (hy : value d f y = 0) :
    x < y ↔ Before d (signs d f x) (signs d f y) :=
  order_with_zero nz (.inl hx) (.inl hy)

theorem label_order (nz : ∃ j ≤ d, f j ≠ 0) (i j : ℕ) :
    rootAt d f i < rootAt d f j ↔
      Before d (signs d f (rootAt d f i)) (signs d f (rootAt d f j)) := by
  have h (k : ℕ) : value d f (rootAt d f k) = 0 ∨ rootAt d f k = 0 := by
    by_cases yes : occupied d f (modulus d f) k
    · exact .inl (rootAt_spec yes).1
    · exact .inr (dite_eq_right yes)
  exact order_with_zero nz (h i) (h j)

end
#print axioms label_order
end FiniteDrawing.FiniteZero.Thom
