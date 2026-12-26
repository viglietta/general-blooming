import Kinematics
import Mathlib.Analysis.Convex.Hull

noncomputable section
namespace SaddleKin

def stop (n T k : ℝ) := T * (1 + k/n)
def center (n T i : ℝ) := -T * (1 + (i-1/2)/n)
def margin (n : ℝ) := 1/(10*n)

variable {n T i k y : ℝ}

theorem stop_mul (hn : 0 < n) (T k : ℝ) : stop n T k * n = T*(n+k) := by
  unfold stop
  field_simp

theorem center_mul (hn : 0 < n) (T i : ℝ) : center n T i * n = -T*(n+i-1/2) := by
  unfold center
  field_simp
  ring

theorem stop_bounds (hn : 0 < n) (hT : 2*n < T) (hk : 0 ≤ k) (hkn : k ≤ n) :
    0 < stop n T k ∧ stop n T k ≤ 2*T := by
  have htp : 0 < T := by linarith
  unfold stop
  exact ⟨by positivity, by nlinarith [mul_le_mul_of_nonneg_left ((div_le_one hn).mpr hkn) htp.le]⟩

theorem center_bounds (hn : 0 < n) (hT : 2*n < T) (hi : 1 ≤ i) (hin : i ≤ n) :
    -2*T ≤ center n T i ∧ center n T i ≤ -T := by
  have htp : 0 < T := by linarith
  constructor
  · apply le_of_mul_le_mul_right _ hn
    rw [center_mul hn]
    nlinarith
  · apply le_of_mul_le_mul_right _ hn
    rw [center_mul hn]
    nlinarith

theorem adv (hn : 0 < n) (hT : 2*n < T) (hk : 0 ≤ k) (hkn : k ≤ n)
    (hik : i ≤ k) (hy : center n T i - 1/2 ≤ y) :
    1/(8*n) < 1 + y / stop n T k := by
  have ⟨ht, hb⟩ := stop_bounds hn hT hk hkn
  have a := mul_le_mul_of_nonneg_right hy hn.le
  have b := mul_le_mul_of_nonneg_left hik (show 0 ≤ T by linarith)
  have c := center_mul hn T i
  have d := stop_mul hn T k
  field_simp
  linarith

theorem back (hn : 0 < n) (hT : 2*n < T) (hk : 0 ≤ k) (hkn : k ≤ n)
    (hki : k+1 ≤ i) (hy : y ≤ center n T i + 1/2) :
    1 + y / stop n T k < -(1/(8*n)) := by
  have ⟨ht, hb⟩ := stop_bounds hn hT hk hkn
  have a := mul_le_mul_of_nonneg_right hy hn.le
  have b := mul_le_mul_of_nonneg_left hki (show 0 ≤ T by linarith)
  have c := center_mul hn T i
  have d := stop_mul hn T k
  field_simp
  linarith

def chartI (L M K i : ℝ) := intercept i (L*i) M K
theorem intercept_diff {L M K i j : ℝ} (hi : D (L*i) K ≠ 0) (hj : D (L*j) K ≠ 0) :
    chartI L M K j - chartI L M K i =
      (j-i)*(1+L*M) / (D (L*i) K * D (L*j) K) := by
  unfold chartI intercept
  rw [eq_div_iff (mul_ne_zero hi hj), sub_mul, mul_comm (D (L*i) K),
    ← mul_assoc, div_mul_cancel₀ _ hj, mul_comm (D (L*j) K), ← mul_assoc,
    div_mul_cancel₀ _ hi]
  unfold D
  ring

theorem intercept_spacing {L M K i : ℝ}
    (hi : 0 < D (L*i) K) (hi' : D (L*i) K ≤ 1)
    (hj : 0 < D (L*(i+1)) K) (hj' : D (L*(i+1)) K ≤ 1)
    (hm : -(1/100) ≤ L*M) : 99/100 ≤ chartI L M K (i+1) - chartI L M K i := by
  rw [intercept_diff hi.ne' hj.ne', le_div_iff₀ (mul_pos hi hj)]
  nlinarith [mul_le_mul hi' hj' hj.le zero_le_one]

structure Chain (n T : ℝ) where
  I : ℕ → ℝ
  A : ℕ → ℝ
  npos : 0 < n
  large : 2*n < T
  incr : ∀ k : ℕ, 1 ≤ k → (k:ℝ)+1 ≤ n → 99/100 ≤ I (k+1) - I k
  rule : ∀ k : ℕ, 1 ≤ k → (k:ℝ)+1 ≤ n →
    A (k+1) - A k = (I (k+1) - I k) / stop n T k

namespace Chain
variable (s : Chain n T) {i j k : ℕ}
def F (i : ℕ) (y : ℝ) := line (s.I i) (s.A i) y

theorem step (hk : 1 ≤ k) (hkn : (k:ℝ)+1 ≤ n) (y : ℝ) :
    s.F (k+1) y - s.F k y = (s.I (k+1) - s.I k) * (1 + y / stop n T k) := by
  have e := congrArg (· * y) (s.rule k hk hkn)
  unfold F line
  simp only [div_eq_mul_inv] at *
  linarith

theorem advance (hi : 1 ≤ i) (hik : i ≤ k) (hkn : (k:ℝ)+1 ≤ n)
    (hy : center n T i - 1/2 ≤ y) :
    margin n < s.F (k+1) y - s.F k y := by
  have h := hi.trans hik
  have m := adv s.npos s.large (Nat.cast_nonneg k) (by linarith)
    (show (i:ℝ) ≤ k by exact_mod_cast hik) hy
  have a := s.incr k h hkn
  have p := s.npos
  rw [s.step h hkn]
  calc
    margin n < 99/100 * (1/(8*n)) := by unfold margin; field_simp; norm_num
    _ ≤ _ := mul_le_mul a m.le (by positivity) (by linarith)

theorem retreat (hk : 1 ≤ k) (hki : k < i) (hin : (i:ℝ) ≤ n)
    (hy : y ≤ center n T i + 1/2) :
    margin n < s.F k y - s.F (k+1) y := by
  have h : (k:ℝ)+1 ≤ i := by exact_mod_cast hki
  have hkn := h.trans hin
  have m := back s.npos s.large (Nat.cast_nonneg k) (by linarith) h hy
  have a := s.incr k hk hkn
  have p := s.npos
  rw [← neg_sub, s.step hk hkn, ← mul_neg]
  calc
    margin n < 99/100 * (1/(8*n)) := by unfold margin; field_simp; norm_num
    _ ≤ _ := mul_le_mul a (by linarith) (by positivity) (by linarith)

theorem ahead (hi : 1 ≤ i) (hij : i < j) (hjn : (j:ℝ) ≤ n)
    (hy : center n T i - 1/2 ≤ y) :
    margin n < s.F j y - s.F i y := by
  induction j, hij using Nat.le_induction with
  | base =>
    push_cast at hjn
    exact s.advance hi (le_refl i) hjn hy
  | succ k hk ih =>
    push_cast at hjn
    have e := s.advance hi (show i ≤ k by omega) hjn hy
    have f := ih (by linarith)
    have hp := s.npos
    have hm : 0 < margin n := by unfold margin; positivity
    linarith

theorem behind (hj : 1 ≤ j) (hji : j < i) (hin : (i:ℝ) ≤ n)
    (hy : y ≤ center n T i + 1/2) :
    margin n < s.F j y - s.F i y := by
  have aux : ∀ k : ℕ, j < k → k ≤ i → margin n < s.F j y - s.F k y := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact fun h => s.retreat hj h hin hy
    | succ k hk ih =>
      intro h
      have e := s.retreat (show 1 ≤ k by omega) h hin hy
      have f := ih (by omega)
      have hp := s.npos
      have hm : 0 < margin n := by unfold margin; positivity
      linarith
  exact aux i hji le_rfl

theorem unique_min (hi : 1 ≤ i) (hj : 1 ≤ j) (hne : j ≠ i)
    (hin : (i:ℝ) ≤ n) (hjn : (j:ℝ) ≤ n) (hy : |y - center n T i| ≤ 1/2) :
    margin n < s.F j y - s.F i y := by
  rcases lt_or_gt_of_ne hne with e | e
  · exact s.behind hj e hin (by linarith [(abs_le.mp hy).2])
  · exact s.ahead hi e hjn (by linarith [(abs_le.mp hy).1])

end Chain

end SaddleKin
