import AngleRange

noncomputable section
namespace SaddleKin
open Real

theorem turn_phase (d : V) (t : ℝ) (hd : 0 < sq d) :
    cos (2*arctan (√(sq d)*t)) = C d t ∧
    sin (2*arctan (√(sq d)*t)) = √(sq d)*U d t := by
  have h : (√(sq d)*t)^2 = sq d*t^2 := by rw [mul_pow,sq_sqrt hd.le]
  rw [cos_two_mul, sin_two_mul, cos_sq_arctan,sin_arctan,cos_arctan]
  have pos := chart_pos d t
  rw [h]
  unfold C U B
  constructor
  · field_simp
    ring
  · rw [mul_assoc, div_mul_div_comm, mul_self_sqrt pos.le]
    ring

theorem sin_phase {d : V} (hd : 0 < sq d) (c t : ℝ) :
    sin (angle d c t) = cos (arctan (c/√(sq d))) * ratio d c t := by
  rw [angle, sin_add,sin_pi_div_two,cos_pi_div_two,zero_mul,one_mul,add_zero,cos_sub, (turn_phase d t hd).1, (turn_phase d t hd).2,
    sin_arctan, cos_arctan]
  unfold ratio
  have hp := sqrt_pos.mpr hd
  have : 0 < √(1+(c / √(sq d))^2) := by positivity
  field_simp

theorem phase_flat {d : V} (hd : 0 < sq d) (c : ℝ) :
    angle d c (firstFlat d c) = π := by
  have hx := flat_signs hd c
  have low := arctan_strictMono (show 0 < √(sq d)*firstFlat d c from
    mul_pos (sqrt_pos.mpr hd) hx.2)
  rw [arctan_zero] at low
  have lo : 0 < angle d c (firstFlat d c) := by
    unfold angle
    linarith [arctan_lt_pi_div_two (c/√(sq d))]
  have hi : angle d c (firstFlat d c) < 2*π := by
    unfold angle
    linarith [arctan_lt_pi_div_two (√(sq d)*firstFlat d c),neg_pi_div_two_lt_arctan (c/√(sq d))]
  apply sub_eq_zero.mp
  rw [← sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith),
      sin_sub_pi,sin_phase hd,ends_flat hd,mul_zero,neg_zero]

namespace Side
variable {n T M E K L δ : ℝ} (d : Side) (s : Scale n T M E K L δ) {i : ℕ}

def opening (j : ℕ) := angle (d.Dvec s j) (d.tiltRate s j)

theorem opening_flat (hi : 1 ≤ i) (hb : (i:ℝ) ≤ n) :
    d.opening s i (d.flat s i) = π :=
  phase_flat (zero_lt_one.trans_le (d.norm_axis s hi hb).1) _

theorem opening_small (hi : 1 ≤ i) (hb : (i:ℝ) ≤ n) {t : ℝ} (ht : 2*|t| ≤ K) :
    4*π/9 ≤ d.opening s i t ∧ d.opening s i t ≤ 5*π/9 := by
  obtain ⟨h,h'⟩ := d.norm_axis s hi hb
  have hd := sq_sqrt (zero_le_one.trans h)
  have ha := sqrt_nonneg (sq (d.Dvec s i))
  have hl : 1 ≤ √(sq (d.Dvec s i)) := by nlinarith
  have hu : √(sq (d.Dvec s i)) ≤ 2 := by nlinarith [s.tiny]
  have a : |√(sq (d.Dvec s i))*t| ≤ 1/50 := by
    rw [abs_mul,abs_of_nonneg ha]
    nlinarith [abs_nonneg t,s.tiny]
  have b : |d.tiltRate s i / √(sq (d.Dvec s i))| ≤ 1/50 := by
    rw [abs_div,abs_of_nonneg ha,div_le_iff₀ (by linarith)]
    linarith [d.rate_bound s hi hb,s.tiny]
  have m := abs_le.mp (small_atan a)
  have m' := abs_le.mp (small_atan b)
  unfold opening angle
  constructor <;> linarith [pi_pos]

end Side
end SaddleKin
