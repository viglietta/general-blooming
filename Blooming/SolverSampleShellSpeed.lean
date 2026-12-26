import SolverSampleShellBound

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
set_option maxHeartbeats 400000

variable {ι κ : Type*} {L : ι → Side} {K : κ → Side}
  {μ t τ φ D : ℝ} {P Q : Point} {i j : ι} {k : κ} {I H : Side} {b : Bool}

variable {A B c d e p q z : ℝ}

def rate (A t : ℝ) := t^2/(2*A+t)

theorem rate_pos (a : 0 < A) (w : 0 < t) : 0 < rate A t := by
  unfold rate
  positivity

theorem gain_le (a : 0 < A) (w : 0 < t) (v : τ ∈ Set.Icc (0:ℝ) 1) :
    gain A t τ ≤ t := by
  have h := gain_nonneg a t v
  nlinarith only [w,gain_eq A t v,mul_nonneg a.le h,sq_nonneg (t*τ)]

theorem rate_bound (a : 0 < A) (w : 0 < t) (v : τ ∈ Set.Icc (0:ℝ) 1) :
    rate A t * (1-τ) ≤ gain A t τ := by
  rw [rate,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have k := mul_le_mul_of_nonneg_left (gain_le a w v) (gain_nonneg a t v)
  have r := mul_nonneg (sq_nonneg t) (mul_nonneg v.1 (sub_nonneg.mpr v.2))
  linarith only [k,r,gain_eq A t v]

theorem support_rate (a : 0 < A) (h : 0 < B) (l : c < 1)
    (g : 0 ≤ d) (m : 0 ≤ e) (f : (A-B)*(e-d) ≥ 0)
    (x : 0 ≤ p) (y : 0 ≤ q) (u : p*(A+d)-q*(A+c*e) ≤ 2*z)
    (v : q*(B+e)-p*(B+c*d) ≤ 2*z) :
    p*A*(1-c)*d ≤ (2*(A+B+2*e))*z := by
  have k := sub_pos.mpr l
  have r := mul_le_mul_of_nonneg_left u (show 0 ≤ B+e by positivity)
  have s := mul_le_mul_of_nonneg_left v (show 0 ≤ A+e by positivity)

  have k₁ : 0 ≤ p*e*(1-c)*d := by positivity
  have k₂ : 0 ≤ q*e*(1-c)*(B+e) := by positivity
  linarith only [r,s,k₁,k₂,mul_nonneg x f]

def pairRate (A B c t : ℝ) := A*(1-c)*rate A t/(2*(A+B+2*t))

theorem pairRate_pos (a : 0 < A) (h : 0 < B) (l : c < 1) (w : 0 < t) :
    0 < pairRate A B c t := by
  have := sub_pos.mpr l
  have r := rate_pos a w
  unfold pairRate
  positivity

theorem linear_rate (a : 0 < A) (h : 0 < B) (l : c < 1) (w : 0 < t)
    (v : τ ∈ Set.Icc (0:ℝ) 1)
    (m : 0 ≤ e) (m' : e ≤ t) (f : (A-B)*(e-gain A t τ) ≥ 0)
    (x : 0 ≤ p) (y : 0 ≤ q) (r : 0 ≤ z)
    (u : p*(A+gain A t τ)-q*(A+c*e) ≤ 2*z)
    (k : q*(B+e)-p*(B+c*gain A t τ) ≤ 2*z) :
    pairRate A B c t * p * (1-τ) ≤ z := by
  have := sub_pos.mpr l
  have h₁ := support_rate a h l (gain_nonneg a t v) m f x y u k
  have h₂ := mul_le_mul_of_nonneg_left (rate_bound a w v) (show 0 ≤ p*A*(1-c) by positivity)
  rw [pairRate,div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left m' r]

#print axioms linear_rate
#print axioms pairRate_pos
end TriangleTree.Book.Jacket
