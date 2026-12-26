import ShellFamily

namespace SaddleShell
noncomputable section
open Set Real
namespace LeafRef
variable {ι : Type*} (H : Ports ι) (i : ι) {x y p : ℝ}

def c : ℝ := √(1/2)
theorem c_pos : 0 < c := by unfold c; positivity
theorem c_sq : c^2 = 1/2 := Real.sq_sqrt (by norm_num)

def L (j : Fin 3) : Side :=
  if j = 0 then ⟨0,-1,-1,0,by norm_num⟩
  else if j = 1 then ⟨c,c,c*(1+H.b i),0,by linarith [c_sq]⟩
  else ⟨-c,c,c*(1-H.a i),0,by linarith [c_sq]⟩

theorem slack_bottom (x y p : ℝ) :
    (L H i 0).slack x y p = y-1 := by
  simp [L,Side.slack]; ring

theorem slack_right (x y p : ℝ) :
    (L H i 1).slack x y p = c*(1+H.b i-x-y) := by
  simp [L,Side.slack]; ring

theorem slack_left (x y p : ℝ) :
    (L H i 2).slack x y p = c*(1+x-H.a i-y) := by
  simp [L,Side.slack]; ring

theorem three (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by omega

def reference : Frame (L H i) where
  X _ := (H.a i+H.b i)/2
  Y _ := 1+(H.b i-H.a i)/4
  cx := continuous_const
  cy := continuous_const
  inside := by
    intro j p _
    rcases three j with rfl|rfl|rfl
    · rw [slack_bottom]; linarith [H.length i]
    · rw [slack_right]; exact mul_pos c_pos (by linarith [H.length i])
    · rw [slack_left]; exact mul_pos c_pos (by linarith [H.length i])
  bounded := by
    intro x y h
    have ha := h 0
    have hb := h 1
    have hc := h 2
    simp [L] at ha hb hc
    have h1 : x+y ≤ 0 := le_of_mul_le_mul_left (by linarith : c*(x+y) ≤ c*0) c_pos
    have h2 : -x+y ≤ 0 := le_of_mul_le_mul_left (by linarith : c*(-x+y) ≤ c*0) c_pos
    exact ⟨by linarith,by linarith⟩

theorem in_cell :
    (x,y,p) ∈ cell (L H i) ↔
      p ∈ UnitRange ∧ 1 ≤ y ∧ y ≤ 1+H.b i-x ∧ y ≤ 1+x-H.a i := by
  constructor
  · rintro ⟨hp,h⟩
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    rw [slack_bottom] at h0
    rw [slack_right] at h1
    rw [slack_left] at h2
    exact ⟨hp,sub_nonneg.mp h0,sub_nonneg.mp (nonneg_of_mul_nonneg_right h1 c_pos),
      sub_nonneg.mp (nonneg_of_mul_nonneg_right h2 c_pos)⟩
  · rintro ⟨hp,h0,h1,h2⟩
    refine ⟨hp,fun j => ?_⟩
    rcases three j with rfl|rfl|rfl
    · rw [slack_bottom]; exact sub_nonneg.mpr h0
    · rw [slack_right]; exact mul_nonneg c_pos.le (sub_nonneg.mpr h1)
    · rw [slack_left]; exact mul_nonneg c_pos.le (sub_nonneg.mpr h2)

theorem tent_in (hx : x ∈ Icc (H.a i) (H.b i)) :
    H.tent i x = min (x-H.a i) (H.b i-x) :=
  max_eq_right (le_min (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2))

theorem domain : H.block (some i) = cell (L H i) := by
  ext ⟨x,y,p⟩
  rw [in_cell]
  change (x ∈ Icc (H.a i) (H.b i) ∧ y ∈ Icc 1 (1+H.tent i x) ∧ p ∈ UnitRange) ↔ _
  constructor
  · rintro ⟨hx,⟨hy,ht⟩,hp⟩
    rw [tent_in H i hx] at ht
    exact ⟨hp,hy,by linarith [min_le_right (x-H.a i) (H.b i-x)],
      by linarith [min_le_left (x-H.a i) (H.b i-x)]⟩
  · rintro ⟨hp,hy,h1,h2⟩
    have hx : x ∈ Icc (H.a i) (H.b i) := ⟨by linarith,by linarith⟩
    refine ⟨hx,⟨hy,?_⟩,hp⟩
    rw [tent_in H i hx]
    have hh : y-1 ≤ min (x-H.a i) (H.b i-x) := le_min (by linarith) (by linarith)
    linarith

theorem on_lateral :
    (x,y,p) ∈ lateral (L H i) ↔ p ∈ UnitRange ∧ x ∈ Icc (H.a i) (H.b i) ∧
      (y = 1 ∨ y = 1+H.tent i x) := by
  constructor
  · rintro ⟨h,j,hj⟩
    obtain ⟨hp,hy,h1,h2⟩ := (in_cell H i).mp h
    have hx : x ∈ Icc (H.a i) (H.b i) := ⟨by linarith,by linarith⟩
    refine ⟨hp,hx,?_⟩
    rw [tent_in H i hx]
    rcases three j with rfl|rfl|rfl
    · rw [slack_bottom] at hj
      exact .inl (sub_eq_zero.mp hj)
    · rw [slack_right] at hj
      have he := (mul_eq_zero.mp hj).resolve_left c_pos.ne'
      rw [min_eq_right (by linarith : H.b i-x ≤ x-H.a i)]
      exact .inr (by linarith)
    · rw [slack_left] at hj
      have he := (mul_eq_zero.mp hj).resolve_left c_pos.ne'
      rw [min_eq_left (by linarith : x-H.a i ≤ H.b i-x)]
      exact .inr (by linarith)
  · rintro ⟨hp,hx,hy⟩
    constructor
    · rw [← domain]
      refine ⟨hx,?_,hp⟩
      rcases hy with rfl|rfl
      · exact ⟨le_rfl,le_add_of_nonneg_right (H.tent_nonneg i x)⟩
      · exact ⟨le_add_of_nonneg_right (H.tent_nonneg i x),le_rfl⟩
    · rcases hy with rfl|rfl
      · exact ⟨0,by rw [slack_bottom]; simp⟩
      · rcases le_total (x-H.a i) (H.b i-x) with h|h
        · refine ⟨2,?_⟩
          rw [slack_left,tent_in H i hx,min_eq_left h]
          ring
        · refine ⟨1,?_⟩
          rw [slack_right,tent_in H i hx,min_eq_right h]
          ring

end LeafRef
end
end SaddleShell
