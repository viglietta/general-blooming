import Shell
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace SaddleShell
noncomputable section
open Real

variable {φ s c t T D E A τ r u v w p q : ℝ}

theorem cos80 : cos (4*π/9) ≤ 19/100 := by
  have h := cos_three_mul (4*π/9)
  rw [show 3*(4*π/9) = π/3 + π by ring, cos_add_pi,cos_pi_div_three] at h
  have ha : cos (4*π/9) ≤ 1/2 :=
    (cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ π/3 by positivity)
      (by linarith [pi_pos]) (by linarith [pi_pos])).trans_eq cos_pi_div_three
  have ha' : cos (4*π/9) ≤ 1/3 := by
    nlinarith [pow_le_pow_left₀ (cos_nonneg_of_mem_Icc
      (show 4*π/9 ∈ Set.Icc (-(π/2)) (π/2) by constructor <;> linarith [pi_pos])) ha 3]
  have hb : cos (4*π/9) ≤ 1/4 := by
    nlinarith [pow_le_pow_left₀ (cos_nonneg_of_mem_Icc
      (show 4*π/9 ∈ Set.Icc (-(π/2)) (π/2) by constructor <;> linarith [pi_pos])) ha' 3]
  nlinarith [pow_le_pow_left₀ (cos_nonneg_of_mem_Icc
    (show 4*π/9 ∈ Set.Icc (-(π/2)) (π/2) by constructor <;> linarith [pi_pos])) hb 3]

theorem initial_section (hφ : φ ∈ Set.Icc (4*π/9) (5*π/9)) :
    -(19/100) ≤ cos φ ∧ cos φ ≤ 19/100 ∧ 98/100 ≤ sin φ := by
  have hl : -(19/100) ≤ cos φ := by
    have h := cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ 4*π/9 by positivity)
      (show π-φ ≤ π by linarith [pi_pos,hφ.1]) (by linarith [hφ.2])
    rw [cos_pi_sub] at h
    linarith [cos80]
  have hu := (cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ 4*π/9 by positivity)
      (by linarith [pi_pos,hφ.2]) hφ.1).trans cos80
  have hs := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ φ by linarith [pi_pos,hφ.1])
    (by linarith [pi_pos,hφ.2])
  refine ⟨hl,hu,?_⟩
  nlinarith [sin_sq_add_cos_sq φ]

def inset (φ t T : ℝ) : ℝ := (T+t*cos φ)/sin φ

theorem inset_bounds {b : ℝ} (hb : 0 < b)
    (ht : t ∈ Set.Icc b (101/100*b)) (hT : T ∈ Set.Icc b (101/100*b))
    (hφ : φ ∈ Set.Icc (4*π/9) (5*π/9)) :
    4/5*b < inset φ t T ∧ inset φ t T < 13/10*b := by
  obtain ⟨hl,hu,hs⟩ := initial_section hφ
  have hs' : 0 < sin φ := by linarith
  have ht' := hb.trans_le ht.1
  unfold inset
  constructor
  · rw [lt_div_iff₀ hs']
    nlinarith [ht.2,hT.1,mul_le_mul_of_nonneg_left (sin_le_one φ) hb.le]
  · rw [div_lt_iff₀ hs']
    nlinarith [ht.2,hT.2,mul_le_mul_of_nonneg_left hs hb.le]

def inLeaf (φ r v : ℝ) : ℝ × ℝ :=
  (r*cos φ+v*sin φ, r*sin φ-v*cos φ)

theorem miter (hφ : φ ∈ Set.Icc (4*π/9) (5*π/9)) (t T : ℝ) :
    inLeaf φ (inset φ T t) T = (inset φ t T, t) := by
  have hs : sin φ ≠ 0 := by linarith [(initial_section hφ).2.2]
  apply Prod.ext <;> simp only [inLeaf, inset]
  · apply mul_right_cancel₀ hs
    rw [add_mul,mul_right_comm,div_mul_cancel₀ _ hs,div_mul_cancel₀ _ hs]
    linear_combination T * sin_sq_add_cos_sq φ
  · rw [div_mul_cancel₀ _ hs]
    ring

theorem miter_slice (hm : inLeaf φ E T = (D,t)) (p : ℝ) :
    inLeaf φ (p*E) (p*T) = (p*D,p*t) := by
  simp only [inLeaf, Prod.mk.injEq] at hm ⊢
  rw [← hm.1,← hm.2]
  constructor <;> ring

theorem miter_sign (hm : inLeaf φ E T = (D,t))
    (h : (r,v) = inLeaf φ u w) :
    r*t - v*D = -(u*T-w*E) := by
  simp only [inLeaf, Prod.mk.injEq] at hm h
  rw [h.1,h.2,← hm.1,← hm.2]
  linear_combination (w*E-u*T) * sin_sq_add_cos_sq φ

theorem miter_contact (hm : inLeaf φ E T = (D,t))
    (hr : v*D ≤ r*t) (hu : w*E ≤ u*T)
    (h : (r,v) = inLeaf φ u w) : r*t = v*D ∧ u*T = w*E := by
  constructor <;> linarith [miter_sign hm h]

theorem cell_contact (hm : inLeaf φ E T = (D,t)) (ht : 0 < t) (hT : 0 < T)
    (hr : p*D ≤ r) (hu : q*E ≤ u)
    (h : (r,p*t) = inLeaf φ u (q*T)) :
    r = p*D ∧ u = q*E ∧ p = q := by
  have hr' := mul_le_mul_of_nonneg_right hr ht.le
  have hu' := mul_le_mul_of_nonneg_right hu hT.le
  obtain ⟨a,b⟩ := miter_contact hm (by linarith) (by linarith) h
  have h1 : r = p*D := mul_right_cancel₀ ht.ne' (by linarith)
  have h2 : u = q*E := mul_right_cancel₀ hT.ne' (by linarith)
  rw [h2,miter_slice hm] at h
  exact ⟨h1,h2,mul_right_cancel₀ ht.ne' (congrArg Prod.snd h)⟩

theorem gain_clearance (hA : 0 < A) (hsmall : t^2 < A*D)
    (hτ : τ ∈ Set.Ico (0:ℝ) 1) : gain A t τ < (1-τ)*D := by
  apply lt_of_mul_lt_mul_right _ hA.le
  have h := gain_bound A t (show τ ∈ Set.Icc (0:ℝ) 1 from ⟨hτ.1,hτ.2.le⟩)
  nlinarith [mul_lt_mul_of_pos_right hsmall (sub_pos.mpr hτ.2)]

theorem strip_miter (hA : 0 < A) (ht : 0 < t) (hsmall : t^2 < A*D)
    (hτ : τ ∈ Set.Ico (0:ℝ) 1) (hp : 0 ≤ p) (hr : p*D ≤ r) (hc : -1 ≤ c) :
    p*τ*t*D ≤ (r+p*gain A t τ*c)*t ∧
    (p*τ*t*D = (r+p*gain A t τ*c)*t → p = 0 ∧ r = 0) := by
  have hg := gain_pos hA ht hτ
  have hc' := mul_le_mul_of_nonneg_left hc (mul_nonneg hp hg.le)
  rcases hp.eq_or_lt with hp0 | hp'
  · subst p
    simp only [zero_mul, add_zero] at hr ⊢
    refine ⟨mul_nonneg hr ht.le, fun h => ⟨trivial, ?_⟩⟩
    exact mul_right_cancel₀ ht.ne' (by linarith)
  have h' := mul_lt_mul_of_pos_left (gain_clearance hA hsmall hτ) hp'
  have h'' : p*τ*D < r+p*gain A t τ*c := by linarith
  have hh := mul_lt_mul_of_pos_right h'' ht
  exact ⟨by linarith,fun h => by exfalso; linarith⟩

theorem flat_strip_inward (hA : 0 < A) (ht : 0 < t) (hsmall : t^2 < A*D)
    (hp : 0 ≤ p) (hr : p*D ≤ r) (hc : -1 ≤ c) :
    0 ≤ r+p*gain A t 0*c ∧ (r+p*gain A t 0*c = 0 → p = 0 ∧ r = 0) := by
  have h := strip_miter hA ht hsmall
    (show (0:ℝ) ∈ Set.Ico (0:ℝ) 1 from ⟨le_rfl,zero_lt_one⟩) hp hr hc
  rw [mul_zero,zero_mul,zero_mul] at h
  exact ⟨nonneg_of_mul_nonneg_left h.1 ht,fun he => h.2 (by rw [he,zero_mul])⟩

end
end SaddleShell
