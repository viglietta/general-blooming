import ShellFull
namespace SaddleShell
noncomputable section
open Set Real

namespace EndShift

def scalar (L M : Side) := L.a*M.a + L.b*M.b

def run (L M : Side) (D S : ℝ) := (S+D*scalar L M)/|L.det M|

def adjust (L M : Side) (D a : ℝ) := a*|L.det M| - D*scalar L M

theorem unit_scalar (L M : Side) : |scalar L M| ≤ 1 := by
  have e : (L.det M)^2 + (scalar L M)^2 = 1 := by
    unfold scalar Side.det
    linear_combination (M.a^2+M.b^2)*L.unit + M.unit
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (L.det M)]

variable {μ D d S a : ℝ} {L M : Side}

theorem inset_tiny (h : μ ∈ Ioo (0:ℝ) (1/100)) (hd : D < 13/10*(μ^10)^2) :
    D < μ^10*μ/100 := by
  have h0 := h.1
  have k : μ^9 ≤ μ^2 := pow_le_pow_of_le_one h0.le (by linarith [h.2]) (by decide)
  have sm : μ^9 < 1/200 := by nlinarith [h.2]
  have y : μ^10 < μ/200 := by
    rw [show 10 = 9+1 by decide,pow_succ]
    linarith [mul_lt_mul_of_pos_right sm h0]
  nlinarith [mul_lt_mul_of_pos_left y (pow_pos h0 10)]

theorem travel (h : μ ∈ Ioo (0:ℝ) (1/100)) (hs : μ^10/2 + μ^10/10 ≤ S)
    (hu : S ≤ 11/10*μ^10) (hd : 0 ≤ D) (hd' : D < 13/10*(μ^10)^2)
    (angle : μ ≤ |L.det M|) :
    μ^10/2 < run L M D S ∧ run L M D S < 2*μ^10/μ := by
  have hp := h.1
  have ha := hp.trans_le angle
  have e := abs_le.mp (unit_scalar L M)
  have sm : D < μ^10/100 := by
    linarith [inset_tiny h hd',mul_lt_mul_of_pos_left h.2 (pow_pos hp 10),pow_pos hp 10]
  unfold run
  rw [lt_div_iff₀ ha,div_lt_iff₀ ha]
  constructor
  · linarith [mul_le_mul_of_nonneg_left (Side.det_bound L M) (pow_pos hp 10).le,
      mul_le_mul_of_nonneg_left e.1 hd]
  · have z : 2*μ^10 ≤ 2*μ^10/μ*|L.det M| :=
      (div_mul_cancel₀ _ hp.ne').symm.le.trans
        (mul_le_mul_of_nonneg_left angle (by positivity))
    linarith [mul_le_mul_of_nonneg_left e.2 hd]

theorem allowed (h : μ ∈ Ioo (0:ℝ) (1/100)) (hd : 0 ≤ D)
    (hd' : D < 13/10*(μ^10)^2) (angle : μ ≤ |L.det M|)
    (ha : μ^10/2 < a ∧ a < 2*μ^10/μ) :
    μ^10*μ/3 < adjust L M D a ∧ adjust L M D a < 3*μ^10/μ := by
  have hp := h.1
  have hm := pow_pos hp 10
  have he := abs_le.mp (unit_scalar L M)
  have hs := inset_tiny h hd'
  have hh := mul_pos hm hp
  have ha' : 0 ≤ a := by linarith [ha.1]
  have t : μ^10 < μ^10/μ :=
    (lt_div_iff₀ hp).mpr (by linarith [mul_lt_mul_of_pos_left h.2 hm])
  unfold adjust
  constructor
  · linarith [mul_le_mul_of_nonneg_left angle ha',mul_lt_mul_of_pos_right ha.1 hp,
      mul_le_mul_of_nonneg_left he.2 hd]
  · have h3 : μ^10/μ+2*μ^10/μ = 3*μ^10/μ := by ring
    linarith [mul_le_mul_of_nonneg_left (Side.det_bound L M) ha',
      mul_le_mul_of_nonneg_left he.1 hd,mul_lt_mul_of_pos_left h.2 hm,ha.2]

theorem solve (ne : L.det M ≠ 0) :
    adjust L M D (run L M D S) = S := by
  rw [adjust,run,div_mul_cancel₀ _ (abs_ne_zero.mpr ne)]
  ring

theorem displacement (ne : L.det M ≠ 0) (hl : L.shift = -D)
    (hm : M.shift = adjust L M D a) :
    -L.b*L.dx M + L.a*L.dy M = a * (|L.det M| / L.det M) := by
  unfold Side.dx Side.dy
  rw [hl,hm]
  field_simp
  unfold adjust scalar
  linear_combination (a*|L.det M|-D*(L.a*M.a+L.b*M.b))*L.unit

end EndShift
end
end SaddleShell
