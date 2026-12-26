import StripInset

noncomputable section
namespace FreeNet.Distributed.Twelve.Inset
open SaddlePolygon
open scoped Classical
set_option maxHeartbeats 360000

def contract (c : Point) (f : ℝ) (x : Point) := (1-f) • x + f • c

theorem affine (c : Point) (f : ℝ) (x y z : Point) (a : ℝ) :
    contract c f (x+a • (y-z)) =
    contract c f x + a • (contract c f y - contract c f z) := by
  unfold contract
  module

theorem drift (c : Point) {f : ℝ} (a : 0 ≤ f) (x : Point) :
    ‖contract c f x - x‖ ≤ f*(‖c‖ + ‖x‖) := by
  rw [show contract c f x - x = f • (c-x) by unfold contract; module,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg a]
  exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) a

theorem transfer {S T : Set Point} (h : Convex ℝ T) {c : Point} {f ρ : ℝ}
    (a : 0 < f) (b : f ≤ 1) (disk : Metric.ball c ρ ⊆ T)
    (matchV : ∀ x ∈ S, ∃ y ∈ T, ‖x-y‖ < f*ρ) :
    ∀ x ∈ convexHull ℝ S, contract c f x ∈ interior T := by
  have first : S ⊆ {x | contract c f x ∈ interior T} := by
    intro x hx
    obtain ⟨y,hy,he⟩ := matchV x hx
    let z := c + ((1-f)/f) • (x-y)
    have hz : z ∈ Metric.ball c ρ := by
      rw [Metric.mem_ball,dist_eq_norm,show z-c = ((1-f)/f) • (x-y) by unfold z; abel,
        norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (sub_nonneg.mpr b) a.le),
        div_mul_eq_mul_div,div_lt_iff₀ a]
      linarith only [mul_nonneg a.le (norm_nonneg (x-y)),he]
    have e := h.combo_self_interior_mem_interior hy
      (interior_maximal disk Metric.isOpen_ball hz) (sub_nonneg.mpr b) a (sub_add_cancel _ _)
    have eq : (1-f) • y + f • z = contract c f x := by
      unfold z contract
      rw [smul_add,smul_smul,mul_div_cancel₀ _ a.ne']
      module
    rwa [eq] at e
  have cv : Convex ℝ {x | contract c f x ∈ interior T} := by
    intro x hx y hy u v hu hv uv
    have e := h.interior (show contract c f x ∈ interior T from hx)
      (show contract c f y ∈ interior T from hy) hu hv uv
    change contract c f (u • x + v • y) ∈ interior T
    rw [show contract c f (u • x + v • y) = u • contract c f x + v • contract c f y by
      unfold contract
      rw [show v = 1-u by linarith]
      module]
    exact e
  exact fun _ hx => convexHull_min first cv hx

end FreeNet.Distributed.Twelve.Inset
end
