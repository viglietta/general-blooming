import ShellCreaseCell

namespace SaddleShell
noncomputable section
open Set Real
namespace Crease

variable {ι : Type*} {H : Ports ι} {μ : ℝ} {F : Family H μ}
    {m : Option ι} {D : Set Point} {N X Y : Point} {p t : ℝ}

theorem unit_abs (I : Side) : |I.a| ≤ 1 ∧ |I.b| ≤ 1 := by
  constructor <;> apply abs_le.mpr <;> constructor <;>
    nlinarith [I.unit,sq_nonneg I.a,sq_nonneg I.b]

theorem small_t (M : Model D μ) (j : Fin (M.n+1)) (hj : 0 < (M.K j).shift) :
    4*M.t < (M.K j).shift := by
  have hp := M.F.small.1
  have ha := mul_lt_mul_of_pos_right (scale_separation M.F.small).2 (pow_pos hp 10)
  have hb := mul_lt_mul_of_pos_right (quarter_power M.F.small) (sq_pos_of_pos (pow_pos hp 10))
  linarith [M.size.1.2,M.size.2 j hj,show 0 < μ^10*μ by positivity]

def Narrow (N : Point) : Prop := 4*|N.1| ≤ |N.2.2| ∧ 4*|N.2.1| ≤ |N.2.2|

theorem narrow_base (h : Horizontal N) : Narrow N := by
  unfold Narrow
  simp [h.1,h.2]

theorem narrow_side {I : Side} (h : Lateral I t N) (ht : 0 < t)
    (hi : 4*t < I.shift) : Narrow N := by
  obtain ⟨k,hx,hy,hz⟩ := h
  have he := congrArg abs (eq_neg_of_add_eq_zero_left hz)
  rw [abs_mul,abs_neg,abs_mul,abs_of_pos ht,abs_of_pos (by linarith : 0 < I.shift)] at he
  have hk : 4*|k| ≤ |N.2.2| := by
    apply le_of_mul_le_mul_right _ ht
    linarith [mul_le_mul_of_nonneg_left hi.le (abs_nonneg k)]
  unfold Narrow
  rw [hx,hy,abs_mul,abs_mul]
  constructor
  · linarith [mul_le_mul_of_nonneg_left (unit_abs I).1 (abs_nonneg k)]
  · linarith [mul_le_mul_of_nonneg_left (unit_abs I).2 (abs_nonneg k)]

theorem narrow (C : Cuts F) (l : Cuts.Label F m) (h : Form N l) : Narrow N := by
  cases l with
  | front => exact narrow_base h
  | rear => exact narrow_base h
  | side i hi =>
    exact narrow_side h (F.panel m).positive (small_t (F.panel m) i (C.outward m i hi))

theorem vertical_ne (hn : Proper N) (h : Narrow N) : N.2.2 ≠ 0 := by
  intro hz
  obtain ⟨h1,h2⟩ := h
  rw [hz,abs_zero] at h1 h2
  exact hn ⟨abs_eq_zero.mp (by linarith [abs_nonneg N.1]),
    abs_eq_zero.mp (by linarith [abs_nonneg N.2.1]),hz⟩

def radial (I : Side) (X Y : Point) := (sectionAt I X).1 - (sectionAt I Y).1

theorem radial_bound (I : Side) (h : Narrow (sub3 X Y)) :
    2*|radial I X Y| ≤ |X.2.2 - Y.2.2| := by
  have he : radial I X Y = -(I.a*(X.1-Y.1)+I.b*(X.2.1-Y.2.1)) := by
    simp only [radial,sectionAt,Side.slack]
    ring
  rw [he,abs_neg]
  obtain ⟨h1,h2⟩ := h
  simp only [sub3] at h1 h2
  have hh := abs_add_le (I.a*(X.1-Y.1)) (I.b*(X.2.1-Y.2.1))
  rw [abs_mul,abs_mul] at hh
  linarith [mul_le_mul_of_nonneg_right (unit_abs I).1 (abs_nonneg (X.1-Y.1)),
    mul_le_mul_of_nonneg_right (unit_abs I).2 (abs_nonneg (X.2.1-Y.2.1))]

theorem reflected_bound {φ r z : ℝ} (ha : φ ∈ Icc (4*π/9) (5*π/9)) (h : 2*|r| ≤ |z|) :
    |r*sin φ - z*cos φ| ≤ 69/100*|z| := by
  have hc : |cos φ| ≤ 19/100 := abs_le.mpr ⟨(initial_section ha).1,(initial_section ha).2.1⟩
  have hh := abs_sub (r*sin φ) (z*cos φ)
  rw [abs_mul,abs_mul] at hh
  linarith [mul_le_mul_of_nonneg_left (abs_sin_le_one φ) (abs_nonneg r),
    mul_le_mul_of_nonneg_left hc (abs_nonneg z)]

theorem cones_disjoint {φ r z s w : ℝ} (ha : φ ∈ Icc (4*π/9) (5*π/9))
    (hr : 2*|r| ≤ |z|) (hs : 2*|s| ≤ |w|) (hz : z ≠ 0)
    (he : r = s*cos φ+w*sin φ) (hf : z = s*sin φ-w*cos φ) : False := by
  have hg : w = r*sin φ-z*cos φ := by
    rw [he,hf]
    linear_combination -w * sin_sq_add_cos_sq φ
  have h1 := reflected_bound ha hr
  have h2 := reflected_bound ha hs
  rw [← hg] at h1
  rw [← hf] at h2
  linarith [abs_pos.mpr hz]

end Crease
end
end SaddleShell
