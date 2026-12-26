import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

namespace SaddleMount

variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem affine_box (f : (ι → ℝ) → ι → ℝ) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (aff : ∀ x y (t : ℝ) i, f (x + t • y) i = f x i + t * (f y i - f 0 i))
    (inward : ∀ x, (∀ i, |x i| ≤ r i) → ∀ i, |f x i| < r i) :
    ∃ x, (∀ i, |x i| < r i) ∧ f x = x ∧ ∀ y, f y = y → y = x := by
  let A : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) := {
    toFun := fun x i => x i - (f x i - f 0 i)
    map_add' := by
      intro x y
      funext i
      have ha := aff x y 1 i
      rw [one_smul] at ha
      simp only [Pi.add_apply]
      linarith
    map_smul' := by
      intro t y
      funext i
      have ha := aff 0 y t i
      rw [zero_add] at ha
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      linarith }
  have bound (x : ι → ℝ) (d : ℝ) (hd0 : 0 ≤ d) (hx : A x = d • f 0) : ∀ i, |x i| ≤ d * r i := by
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
      (fun j => |x j| / r j) Finset.univ_nonempty
    let m := |x i| / r i
    have hm : ∀ j, |x j| ≤ m * r j := fun j =>
      (div_le_iff₀ (hr j)).mp (hi j (Finset.mem_univ _))
    have md : m ≤ d := by
      by_contra! hd
      have mp := lt_of_le_of_lt hd0 hd
      have hb : ∀ j, |(m⁻¹ • x) j| ≤ r j := by
        intro j
        simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr mp)]
        exact (inv_mul_le_iff₀ mp).mpr (hm j)
      have hbn : ∀ j, |((-m⁻¹) • x) j| ≤ r j := by
        intro j
        simp only [neg_smul, Pi.neg_apply, abs_neg]
        exact hb j
      have hu := abs_lt.mp (inward _ hb i)
      have hv := abs_lt.mp (inward _ hbn i)
      have hi' : x i - (f x i - f 0 i) = d * f 0 i := congrFun hx i
      have hu' := aff 0 x m⁻¹ i
      have hv' := aff 0 x (-m⁻¹) i
      rw [zero_add] at hu' hv'
      have up : m * f (m⁻¹ • x) i = x i + (m-d) * f 0 i := by
        rw [hu']
        field_simp
        linarith
      have vp : m * f ((-m⁻¹) • x) i = -x i + (m+d) * f 0 i := by
        rw [hv']
        field_simp
        linarith
      have small : |x i| < m * r i := by
        apply abs_lt.mpr
        constructor
        · by_cases sign : f 0 i ≤ 0
          · linarith [mul_lt_mul_of_pos_left hu.1 mp,
              mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hd.le) sign]
          · linarith [mul_lt_mul_of_pos_left hv.2 mp,
              mul_nonneg (add_nonneg mp.le hd0) (le_of_not_ge sign)]
        · by_cases sign : f 0 i ≤ 0
          · linarith [mul_lt_mul_of_pos_left hv.1 mp,
              mul_nonpos_of_nonneg_of_nonpos (add_nonneg mp.le hd0) sign]
          · linarith [mul_lt_mul_of_pos_left hu.2 mp,
              mul_nonneg (sub_nonneg.mpr hd.le) (le_of_not_ge sign)]
      exact (lt_irrefl _ (by simpa only [m, div_mul_cancel₀ _ (hr i).ne'] using small))
    exact fun j => (hm j).trans (mul_le_mul_of_nonneg_right md (hr j).le)
  have inj : Function.Injective A := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    funext i
    have hi := bound x 0 le_rfl (by simpa using hx) i
    rw [zero_mul] at hi
    exact abs_nonpos_iff.mp hi
  obtain ⟨x, hx⟩ := LinearMap.injective_iff_surjective.mp inj (f 0)
  have hfix (y : ι → ℝ) : A y = f 0 ↔ f y = y := by
    simp only [funext_iff]
    apply forall_congr'
    intro i
    change y i - (f y i - f 0 i) = f 0 i ↔ _
    constructor <;> intro h <;> linarith
  have fx := (hfix x).mp hx
  have h := inward x (by simpa using bound x 1 zero_le_one (by simpa using hx))
  rw [fx] at h
  exact ⟨x, h, fx, fun y hy => inj (((hfix y).mpr hy).trans hx.symm)⟩

#print axioms SaddleMount.affine_box

end SaddleMount
