import ShellHinge
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

namespace SaddleShell
noncomputable section
open Real

variable {φ β γ D t S r s u v d e x : ℝ}

def ray (D t φ r : ℝ) : ℝ × ℝ := (D+r*cos φ,t+r*sin φ)

theorem ray_continuous (D t r : ℝ) : Continuous (fun φ => ray D t φ r) := by
  unfold ray
  fun_prop

theorem ray_isometry (D t φ r s z w : ℝ) :
    (z-w)^2 + ((ray D t φ r).1-(ray D t φ s).1)^2 +
      ((ray D t φ r).2-(ray D t φ s).2)^2 = (z-w)^2+(r-s)^2 := by
  simp only [ray]
  linear_combination (r-s)^2 * sin_sq_add_cos_sq φ

theorem ray_injective (D t φ : ℝ) : Function.Injective (ray D t φ) := by
  intro r s h
  have hh := ray_isometry D t φ r s 0 0
  rw [h] at hh
  nlinarith

@[simp] theorem ray_flat (D t r : ℝ) : ray D t π r = (D-r,t) := by
  simp [ray,sub_eq_add_neg]

theorem ray_projection (D t φ r : ℝ) :
    (ray D t φ r).1*sin φ - (ray D t φ r).2*cos φ = D*sin φ - t*cos φ := by
  simp only [ray]
  ring

theorem layer_gap (ht : 0 < t) (hD : 3*t/4 ≤ D)
    (hφ : φ ∈ Set.Icc (4*π/9) π) :
    0 ≤ sin φ ∧ 0 < D*sin φ - t*cos φ := by
  have h := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ φ by linarith [hφ.1,pi_pos]) hφ.2
  have hc := (cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ 4*π/9 by positivity)
      hφ.2 hφ.1).trans cos80
  have hd : 0 < D := by linarith
  refine ⟨h,?_⟩
  rcases lt_or_ge (cos φ) 0 with hneg | hpos
  · exact sub_pos.mpr ((mul_neg_of_pos_of_neg ht hneg).trans_le (mul_nonneg hd.le h))
  have hs : 1/2 ≤ sin φ := by nlinarith [sin_sq_add_cos_sq φ]
  nlinarith

theorem own_layer (hr : 0 ≤ r) (hu : 0 ≤ u)
    (hφ : φ ∈ Set.Icc (4*π/9) π)
    (h : ray D t φ r = (D+u,t)) : r = 0 ∧ u = 0 := by
  rcases hφ.2.eq_or_lt with hπ | hπ
  · rw [hπ,ray_flat,Prod.mk.injEq] at h
    constructor <;> linarith [h.1]
  have hs := sin_pos_of_pos_of_lt_pi (show 0 < φ by linarith [hφ.1,pi_pos]) hπ
  simp only [ray,Prod.mk.injEq] at h
  have hz := (mul_eq_zero.mp (show r*sin φ = 0 by linarith [h.2])).resolve_right hs.ne'
  rw [hz,zero_mul] at h
  exact ⟨hz,by linarith [h.1]⟩

theorem opposite_layers (ht : 0 < t) (hD : 3*t/4 ≤ D)
    (hφ : φ ∈ Set.Icc (4*π/9) π) (hs : 0 ≤ s) (hv : 0 ≤ v) (r u : ℝ) :
    (u,(0:ℝ)) ≠ (D+v,t) ∧
    (u,(0:ℝ)) ≠ ray D t φ s ∧
    ray 0 0 φ r ≠ (D+v,t) ∧
    ray 0 0 φ r ≠ ray D t φ s := by
  obtain ⟨hsi,hg⟩ := layer_gap ht hD hφ
  have hf := ray_projection 0 0 φ r
  refine ⟨fun h => ht.ne (congrArg Prod.snd h), ?_, ?_, ?_⟩
  · intro h
    have h' : 0 = t+s*sin φ := congrArg Prod.snd h
    linarith [mul_nonneg hs hsi]
  · intro h
    rw [h] at hf
    simp only at hf
    nlinarith [mul_nonneg hv hsi]
  · intro h
    rw [h,ray_projection] at hf
    linarith

theorem parallel_axis_bound {P : Type*} [MetricSpace P]
    {i j k l : P} {a b : ℝ}
    (hij : dist i j ≤ b) (hkl : dist k l ≤ b) (hjk : dist j k ≤ a) :
    dist i l ≤ a + 2*b := by
  linarith [dist_triangle i j k,dist_triangle i k l]

theorem tubes_disjoint {P : Type*} [MetricSpace P] {i j k l : P}
    {a b η : ℝ} (hij : dist i j ≤ a) (hkl : dist k l ≤ b)
    (hsep : η ≤ dist i l) (h : a+b < η) : j ≠ k := by
  intro he
  rw [he] at hij
  linarith [dist_triangle i k l]

def spanLen (S t : ℝ) := Real.sqrt (S^2 + t^2)
def tilt (S t : ℝ) := arctan (t/S)

theorem tilt_bounds (hS : 0 < S) (ht : 0 < t) :
    0 < tilt S t ∧ tilt S t < π/2 :=
  ⟨arctan_pos.mpr (div_pos ht hS),arctan_lt_pi_div_two _⟩

theorem tilt_components (hS : 0 < S) (t : ℝ) :
    spanLen S t * cos (tilt S t) = S ∧ spanLen S t * sin (tilt S t) = t := by
  have hL : spanLen S t = S * √(1+(t/S)^2) := by
    unfold spanLen
    have hsq : S^2 + t^2 = S^2*(1+(t/S)^2) := by
      rw [div_pow,mul_add,mul_one,mul_div_cancel₀ _ (by positivity : S^2 ≠ 0)]
    rw [hsq,Real.sqrt_mul (sq_nonneg S),Real.sqrt_sq hS.le]
  have hq : √(1+(t/S)^2) ≠ 0 := by positivity
  rw [hL,tilt,cos_arctan,sin_arctan]
  constructor
  · rw [mul_assoc,mul_div_cancel₀ _ hq,mul_one]
  · rw [mul_assoc,mul_div_cancel₀ _ hq,mul_div_cancel₀ _ hS.ne']

def release (S t β d : ℝ) : ℝ × ℝ := ray S t (π-β) d
def land (S t γ d : ℝ) : ℝ × ℝ := ray 0 0 γ (spanLen S t+d)

theorem release_formula (S t β d : ℝ) :
    release S t β d = (S-d*cos β,t+d*sin β) := by
  simp only [release,ray,cos_pi_sub,sin_pi_sub,mul_neg]
  rw [sub_eq_add_neg]

theorem bridge_path (S t d : ℝ) :
    Continuous (fun β => release S t β d) ∧ Continuous (fun γ => land S t γ d) := by
  unfold release land ray
  constructor <;> fun_prop

theorem bridge_endpoints (hS : 0 < S) (t d : ℝ) :
    release S t 0 d = (S-d,t) ∧
    release S t (π-tilt S t) d = land S t (tilt S t) d ∧
    land S t 0 d = (spanLen S t+d,0) ∧
    ray 0 0 (tilt S t) (spanLen S t) = (S,t) := by
  obtain ⟨h1,h2⟩ := tilt_components hS t
  refine ⟨by simp [release],?_,by simp [land,ray],by simp [ray,h1,h2]⟩
  simp [release,land,ray,add_mul,h1,h2]

theorem release_height (hS : 0 < S) (ht : 0 < t) (hd : 0 ≤ d)
    (hβ : β ∈ Set.Icc 0 (π-tilt S t)) :
    t ≤ (release S t β d).2 ∧
    ((release S t β d).2 = t → β = 0 ∨ d = 0) := by
  have hπ : β < π := by linarith [hβ.2,(tilt_bounds hS ht).1]
  rw [release_formula]
  simp only
  refine ⟨le_add_of_nonneg_right (mul_nonneg hd
    (sin_nonneg_of_nonneg_of_le_pi hβ.1 hπ.le)), ?_⟩
  intro h
  rcases hβ.1.eq_or_lt with hb | hb
  · exact Or.inl hb.symm
  exact Or.inr ((mul_eq_zero.mp (show d*sin β = 0 by linarith)).resolve_right
    (sin_pos_of_pos_of_lt_pi hb hπ).ne')

theorem release_contact (hS : 0 < S) (ht : 0 < t) (hd : 0 ≤ d)
    (hβ : β ∈ Set.Icc 0 (π-tilt S t)) {p : ℝ} (hp : p ≤ 1)
    (h : release S t β d = (p*S,p*t)) : p = 1 ∧ d = 0 := by
  have hh := (release_height hS ht hd hβ).1
  rw [h] at hh
  change t ≤ p*t at hh
  have h1 : p = 1 := by nlinarith
  rw [h1,one_mul,one_mul] at h
  exact ⟨h1,ray_injective S t (π-β) (show ray S t (π-β) d = ray S t (π-β) 0 by
    simpa [release,ray] using h)⟩

theorem landing_height (hS : 0 < S) (ht : 0 < t) (hr : 0 < r)
    (hγ : γ ∈ Set.Ioc 0 (tilt S t)) : 0 < (ray 0 0 γ r).2 := by
  have hπ : γ < π := by linarith [hγ.2,(tilt_bounds hS ht).2,pi_pos]
  simpa [ray] using mul_pos hr (sin_pos_of_pos_of_lt_pi hγ.1 hπ)

theorem landing_disjoint (hS : 0 < S) (ht : 0 < t) (hd : 0 ≤ d)
    (hγ : γ ∈ Set.Icc 0 (tilt S t)) (hx : x < spanLen S t) :
    land S t γ d ≠ (x,0) := by
  intro h
  rcases hγ.1.eq_or_lt with he | hp
  · rw [← he,(bridge_endpoints hS t d).2.2.1] at h
    linarith [(Prod.mk.inj h).1]
  · have hl := landing_height hS ht (show 0 < spanLen S t+d by
      unfold spanLen; positivity) ⟨hp,hγ.2⟩
    unfold land at h
    rw [h] at hl
    exact (lt_irrefl 0) hl

theorem landing_contact (h : ray 0 0 γ r = land S t γ d)
    (hr : r ≤ spanLen S t) (hd : 0 ≤ d) : r = spanLen S t ∧ d = 0 := by
  have he := ray_injective 0 0 γ h
  constructor <;> linarith

end
end SaddleShell
