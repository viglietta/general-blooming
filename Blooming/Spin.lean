import Numbered
import MountTurn

noncomputable section
namespace FreeNet

open SaddleKin
abbrev Spin := ℝ × ℝ

def turnAt (d : V) (b : Spin) (h p : V) : V :=
  add h (transform d b.1 b.2 (sub p h))

namespace Spin

def valid (d : V) (b : Spin) := b.1^2 + sq d * b.2^2 = 2*b.2
def dial (d : V) (q x : ℝ) : Spin := (U d (q*x), B d (q*x))
def read (d : V) (q : ℝ) (b : Spin) := b.1 / max 1 (2 - sq d*b.2) / q

variable {d : V} {b : Spin} {q x : ℝ}

theorem valid_dial (d : V) (q x : ℝ) : valid d (dial d q x) := circle _ _

theorem dial_cont (d : V) (q : ℝ) : Continuous (dial d q) := by
  unfold dial U B
  fun_prop (disch := intro i; exact (chart_pos _ _).ne')

theorem read_cont (d : V) (q : ℝ) : Continuous (read d q) := by
  unfold read
  fun_prop (disch := intro i; exact ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))

theorem dial_read (h : valid d b) (hq : 0 < q) (he : sq d * b.2 ≤ 1) :
    dial d q (read d q b) = b := by
  have hp : 0 < 2 - sq d * b.2 := by linarith
  have e : q * read d q b = b.1 / (2 - sq d * b.2) := by
    rw [read,max_eq_right (by linarith : 1 ≤ 2 - sq d * b.2)]
    field_simp
  have den : 1 + sq d * (b.1 / (2 - sq d * b.2))^2 = 2 / (2 - sq d * b.2) := by
    unfold valid at h
    field_simp
    linear_combination sq d * h
  apply Prod.ext
  · change U _ _ = _
    rw [U,e,den]
    field_simp
  · change B _ _ = _
    rw [B,e,den]
    unfold valid at h
    field_simp
    linarith

theorem boundary (h : valid d b) (hq : 0 < q) (hq' : q ≤ 1/100)
    (hd : sq d ≤ 3) (he : sq d * b.2 = 1) : 4 < |read d q b| := by
  have p : sq d * b.1^2 = 1 := by
    unfold valid at h
    rw [show sq d * b.2^2 = b.2 by linear_combination b.2 * he] at h
    rw [show b.1^2 = b.2 by linarith,he]
  rw [read,he,show (2:ℝ)-1=1 by norm_num,max_self,div_one,abs_div,abs_of_pos hq,
    lt_div_iff₀ hq]
  have hsq := mul_le_mul_of_nonneg_right hd (sq_nonneg b.1)
  nlinarith [sq_abs b.1,abs_nonneg b.1]

theorem small_dial (hq : 0 < q) (hq' : q ≤ 1/100) (hd : sq d ≤ 3) (hx : |x| ≤ 5) :
    sq d * (dial d q x).2 < 1 ∧ read d q (dial d q x) = x := by
  have m : |q*x| ≤ 1/20 := by
    rw [abs_mul,abs_of_pos hq]
    nlinarith
  have u : sq d * (q*x)^2 < 1 := by
    have h : (q*x)^2 ≤ (1/20:ℝ)^2 := by nlinarith [abs_le.mp m]
    nlinarith [mul_le_mul_of_nonneg_right hd (sq_nonneg (q*x))]
  have w := chart_pos d (q*x)
  have lt : sq d * B d (q*x) < 1 := by
    rw [B,← mul_div_assoc,div_lt_iff₀ w]
    linarith
  refine ⟨lt,?_⟩
  change U d (q*x) / max 1 (2 - sq d * B d (q*x)) / q = x
  rw [max_eq_right (by linarith : 1 ≤ 2 - sq d * B d (q*x))]
  have h : 2 - sq d * B d (q*x) = 2 / (1 + sq d * (q*x)^2) := by
    unfold B
    generalize q*x = t at w ⊢
    field_simp
    ring
  rw [h,U,div_div_div_cancel_right₀ w.ne']
  field_simp

end Spin
end FreeNet
