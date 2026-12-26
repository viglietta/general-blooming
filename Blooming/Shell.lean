import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp

namespace SaddleShell

noncomputable section

def excess (a b h x y : ℝ) : ℝ := a*x+b*y-h

def push (a b d p x y : ℝ) : ℝ × ℝ := (x+p*d*a, y+p*d*b)

theorem excess_push (a b h u v d p x y : ℝ) :
    excess a b h (push u v d p x y).1 (push u v d p x y).2 =
      excess a b h x y + p*d*(a*u+b*v) := by
  unfold excess push
  dsimp
  ring

def gain (S t τ : ℝ) : ℝ := Real.sqrt (S^2+t^2*(1-τ^2))-S

variable {A B t τ p q c d e x y : ℝ}

theorem continuous_gain (S t : ℝ) : Continuous (gain S t) := by
  unfold gain
  fun_prop

@[simp] theorem gain_closed (hA : 0 < A) : gain A t 1 = 0 := by
  simp [gain,Real.sqrt_sq hA.le]

theorem gain_eq (A t : ℝ) (hτ : τ ∈ Set.Icc (0:ℝ) 1) :
    gain A t τ * (2*A+gain A t τ) = t^2*(1-τ^2) := by
  have hc : 0 ≤ 1-τ^2 := by nlinarith [hτ.1,hτ.2]
  unfold gain
  nlinarith [Real.sq_sqrt (show 0 ≤ A^2+t^2*(1-τ^2) by positivity)]

theorem gain_nonneg (hA : 0 < A) (t : ℝ) (hτ : τ ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ gain A t τ := by
  have hc : 0 ≤ 1-τ^2 := by nlinarith [hτ.1,hτ.2]
  unfold gain
  exact sub_nonneg.mpr ((Real.sqrt_sq hA.le).symm.le.trans
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))))

theorem gain_pos (hA : 0 < A) (ht : 0 < t) (hτ : τ ∈ Set.Ico (0:ℝ) 1) :
    0 < gain A t τ := by
  have hc : 0 < 1-τ^2 := by nlinarith [hτ.1,hτ.2]
  unfold gain
  exact sub_pos.mpr ((Real.sqrt_sq hA.le).symm.trans_lt
    (Real.sqrt_lt_sqrt (sq_nonneg A) (lt_add_of_pos_right _ (by positivity))))

theorem gain_bound (A t : ℝ) (hτ : τ ∈ Set.Icc (0:ℝ) 1) :
    gain A t τ * A ≤ t^2*(1-τ) := by
  nlinarith [gain_eq A t hτ, sq_nonneg (gain A t τ), sq_nonneg (t*(1-τ))]

theorem gain_antitone (hA : 0 < A) (hab : A ≤ B) (t : ℝ)
    (hτ : τ ∈ Set.Icc (0:ℝ) 1) : gain B t τ ≤ gain A t τ := by
  have ha := gain_nonneg hA t hτ
  by_contra! h
  have hg := gain_eq A t hτ
  have hg' := gain_eq B t hτ
  nlinarith [mul_pos (sub_pos.mpr h) (show 0 < 2*A+gain A t τ by positivity),
    mul_nonneg (ha.trans h.le)
      (show 0 ≤ (2*B+gain B t τ)-(2*A+gain A t τ) by linarith)]

theorem gain_length (A t : ℝ) (hτ : τ ∈ Set.Icc (0:ℝ) 1) :
    (A+gain A t τ)^2 + (τ*t)^2 = A^2 + t^2 := by
  nlinarith [gain_eq A t hτ]

theorem strip_isometry (A t z w p q : ℝ) (hτ : τ ∈ Set.Icc (0:ℝ) 1) :
    (z-w)^2 + (p*(A+gain A t τ)-q*(A+gain A t τ))^2 +
      (p*τ*t-q*τ*t)^2 = (z-w)^2 + (p*A-q*A)^2 + (p*t-q*t)^2 := by
  linear_combination (p-q)^2 * gain_length A t hτ

theorem strip_front_rear (hA : 0 < A) (ht : 0 < t)
    (hτ : τ ∈ Set.Ico (0:ℝ) 1) (hp : p ∈ Set.Ioc (0:ℝ) 1) :
    0 < p*(A+gain A t τ) ∧ p*τ*t < t := by
  have := gain_pos hA ht hτ
  have := hp.1
  exact ⟨by positivity, mul_lt_of_lt_one_left ht
    ((mul_le_of_le_one_left hτ.1 hp.2).trans_lt hτ.2)⟩

theorem support_separation (hA : 0 < A) (hB : 0 < B) (hc : c < 1)
    (hd : 0 < d) (he : 0 ≤ e) (horder : (A-B)*(e-d) ≥ 0)
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hx : p*(A+d) ≤ q*(A+c*e)) (hy : q*(B+e) ≤ p*(B+c*d)) :
    p = 0 ∧ q = 0 := by
  rcases hp.eq_or_lt with hp0 | hp'
  · subst p
    rw [zero_mul] at hy
    exact ⟨rfl, le_antisymm (nonpos_of_mul_nonpos_left hy (by positivity)) hq⟩
  rcases hq.eq_or_lt with hq0 | hq'
  · subst q
    rw [zero_mul] at hx
    exact False.elim (not_lt_of_ge hx (by positivity))
  have hxc : p*(A+d) ≤ q*(A+e) := hx.trans (mul_le_mul_of_nonneg_left
    (by nlinarith [mul_nonneg (sub_nonneg.mpr hc.le) he]) hq)
  have hyc : q*(B+e) < p*(B+d) := hy.trans_lt (mul_lt_mul_of_pos_left
    (by nlinarith [mul_pos (sub_pos.mpr hc) hd]) hp')
  have hprod := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hxc hyc
    (show 0 ≤ q*(B+e) by positivity) (show 0 < q*(A+e) by positivity)
  exfalso
  nlinarith [mul_nonneg (mul_nonneg hp hq) horder]

theorem strip_pair (hA : 0 < A) (hB : 0 < B)
    (hd : 0 < d) (he : 0 ≤ e) (horder : (A-B)*(e-d) ≥ 0)
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    {a b u v H K X Y : ℝ} (hi : a*a+b*b = 1) (hj : u*u+v*v = 1)
    (hc : a*u+b*v < 1)
    (hxi : excess a b H x y = p*A) (hxj : excess u v K x y ≤ p*B)
    (hyi : excess a b H X Y ≤ q*A) (hyj : excess u v K X Y = q*B)
    (h : push a b d p x y = push u v e q X Y) :
    p = 0 ∧ q = 0 ∧ (x,y) = (X,Y) := by
  have h1 := congrArg (fun P => excess a b H P.1 P.2) h
  have h2 := congrArg (fun P => excess u v K P.1 P.2) h
  rw [excess_push, excess_push, hi, hxi] at h1
  rw [excess_push, excess_push, hj, hyj, mul_comm u a, mul_comm v b] at h2
  obtain ⟨rfl,rfl⟩ := support_separation hA hB hc hd he horder hp hq
    (by linarith) (by linarith)
  exact ⟨rfl,rfl,by simpa [push] using h⟩

theorem both_open (hA : 0 < A) (hB : 0 < B) (ht : 0 < t)
    (hτ : τ ∈ Set.Ico (0:ℝ) 1) :
    0 < gain A t τ ∧ 0 ≤ gain B t τ ∧ (A-B)*(gain B t τ-gain A t τ) ≥ 0 := by
  have hτ' : τ ∈ Set.Icc (0:ℝ) 1 := ⟨hτ.1,hτ.2.le⟩
  refine ⟨gain_pos hA ht hτ, gain_nonneg hB t hτ', ?_⟩
  rcases le_total A B with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
      (sub_nonpos.mpr (gain_antitone hA h t hτ'))
  · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (gain_antitone hB h t hτ'))

theorem bridge_fixed (hA : 0 < A) (hab : A ≤ B) (ht : 0 < t)
    (hτ : τ ∈ Set.Ico (0:ℝ) 1) :
    0 < gain A t τ ∧ 0 ≤ (0:ℝ) ∧ (A-B)*(0-gain A t τ) ≥ 0 := by
  have h := gain_pos hA ht hτ
  exact ⟨h,le_rfl,mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hab)
    (sub_nonpos.mpr h.le)⟩

end
end SaddleShell
