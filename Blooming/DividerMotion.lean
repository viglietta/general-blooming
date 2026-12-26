import ShellAssembly
import ShellTurn
import ShellDock

noncomputable section
namespace SaddleShell.DividerMotion
open Real Set

variable {t φ ψ σ x y r s u v : ℝ} {P Q : Point}

def Initial (ψ : ℝ) := ψ ∈ Ico (4*π/9) π

structure Active (ψ φ : ℝ) : Prop where
  initial : Initial ψ
  range : φ ∈ Icc (4*π/9) π
  kind : ψ ≤ 5*π/9 ∨ 2*π/3 ≤ φ

theorem blade (hψ : ψ ∈ Icc (4*π/9) (5*π/9))
    (hφ : φ ∈ Icc (4*π/9) π) : Active ψ φ :=
  ⟨⟨hψ.1,by linarith [hψ.2,pi_pos]⟩,hφ,.inl hψ.2⟩

theorem divider (hσ : σ ∈ Ioc (0:ℝ) (π/3)) (hφ : φ ∈ Icc (π-σ) π) :
    Active (π-σ) φ :=
  ⟨⟨by linarith [hσ.2,pi_pos],by linarith [hσ.1]⟩,
   ⟨by linarith [hσ.2,hφ.1,pi_pos],hφ.2⟩,.inr (by linarith [hσ.2,hφ.1])⟩

theorem Initial.sine (h : Initial ψ) : 0 < sin ψ :=
  sin_pos_of_pos_of_lt_pi (by linarith [h.1,pi_pos]) h.2

theorem Initial.miter (h : Initial ψ) (t : ℝ) :
    inLeaf ψ (inset ψ t t) t = (inset ψ t t,t) := by
  have hs := h.sine.ne'
  apply Prod.ext <;> simp only [inLeaf,inset]
  · apply mul_right_cancel₀ hs
    rw [add_mul,mul_right_comm,div_mul_cancel₀ _ hs]
    linear_combination t * sin_sq_add_cos_sq ψ
  · rw [div_mul_cancel₀ _ hs]
    ring

theorem Initial.size (h : Initial ψ) (ht : 0 < t) :
    0 < inset ψ t t ∧ (inset ψ t t)^2 + t^2 ≤ 4*t^2 := by
  have hc := (cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ 4*π/9 by positivity)
      h.2.le h.1).trans cos80
  have hl : -1 < cos ψ := by
    nlinarith [sin_sq_add_cos_sq ψ,sq_pos_of_pos h.sine]
  have hu : (1+cos ψ)^2 ≤ 3*(sin ψ)^2 := by
    nlinarith [sin_sq_add_cos_sq ψ,mul_nonneg (show 0 ≤ 1+cos ψ by linarith)
      (show 0 ≤ 1-2*cos ψ by linarith)]
  unfold inset
  refine ⟨div_pos (by nlinarith) h.sine,?_⟩
  rw [div_pow]
  suffices (t+t*cos ψ)^2 / sin ψ^2 ≤ 3*t^2 by linarith
  rw [div_le_iff₀ (sq_pos_of_pos h.sine)]
  linarith [mul_le_mul_of_nonneg_left hu (sq_nonneg t)]

theorem Active.gap (h : Active ψ φ) (ht : 0 < t) :
    0 ≤ sin φ ∧ t/4 < inset ψ t t * sin φ - t*cos φ := by
  have hs := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ φ by linarith [h.range.1,pi_pos])
    h.range.2
  refine ⟨hs,?_⟩
  rcases le_or_gt (2*π/3) φ with hf|hf
  · have hc := cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ 2*π/3 by positivity) h.range.2 hf
    rw [show 2*π/3 = π-π/3 by ring,cos_pi_sub,cos_pi_div_three] at hc
    nlinarith [mul_nonneg (h.initial.size ht).1.le hs]
  have hu := (cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ 4*π/9 by positivity)
      h.range.2 h.range.1).trans cos80
  have hl := cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ φ by linarith [h.range.1,pi_pos])
    (show 2*π/3 ≤ π by linarith [pi_pos]) hf.le
  rw [show 2*π/3 = π-π/3 by ring,cos_pi_sub,cos_pi_div_three] at hl
  have hs' : 4/5 ≤ sin φ := by nlinarith [sin_sq_add_cos_sq φ]
  have hb := (inset_bounds ht (show t ∈ Icc t (101/100*t) from ⟨le_rfl,by linarith⟩)
    (show t ∈ Icc t (101/100*t) from ⟨le_rfl,by linarith⟩)
    ⟨h.initial.1,h.kind.resolve_right hf.not_ge⟩).1
  nlinarith [mul_le_mul_of_nonneg_right hb.le hs]

def parentPt (x y r : ℝ) : ℝ × ℝ := (x+r,y)
def layer (child : Bool) (x y φ r : ℝ) :=
  if child then ray x y φ r else parentPt x y r

theorem incident {rear : Bool} (h : Active ψ φ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (he : layer false (if rear then x else 0) (if rear then y else 0) φ r =
      layer true (if rear then x else 0) (if rear then y else 0) φ s) :
    r = 0 ∧ s = 0 := by
  exact (own_layer hs hr h.range he.symm).symm

def xy (P : Point) : ℝ × ℝ := (P.1,P.2.1)

theorem section_bounds (ht : 0 < t) (h : sqDist P Q ≤ (t/20)^2) :
    |P.1 - Q.1| ≤ t/20 ∧ |P.2.1 - Q.2.1| ≤ t/20 := by
  unfold sqDist at h
  simp only [abs_le]
  constructor <;> constructor <;> nlinarith [sq_nonneg (P.1-Q.1),
    sq_nonneg (P.2.1-Q.2.1),sq_nonneg (P.2.2-Q.2.2)]

theorem opposite {a b : Bool} (h : Active ψ φ) (ht : 0 < t)
    (hs : 0 ≤ s) (hf : xy P = layer a 0 0 φ r)
    (hb : xy Q = layer b (inset ψ t t) t φ s) :
    (t/20)^2 < sqDist P Q := by
  by_contra! far
  obtain ⟨hx,hy⟩ := section_bounds ht far
  obtain ⟨hsi,hg⟩ := h.gap ht
  cases a
  · have hp : P.2.1 = 0 := congrArg Prod.snd hf
    have hq : t ≤ Q.2.1 := by
      change t ≤ (xy Q).2
      rw [hb]
      cases b
      · exact le_rfl
      · exact le_add_of_nonneg_right (mul_nonneg hs hsi)
    linarith [(abs_le.mp hy).1]
  · have hp : P.1*sin φ - P.2.1*cos φ = 0 := by
      change (xy P).1*sin φ - (xy P).2*cos φ = 0
      rw [hf]
      simpa [layer] using ray_projection 0 0 φ r
    have hq : t/4 < Q.1*sin φ - Q.2.1*cos φ := by
      change t/4 < (xy Q).1*sin φ - (xy Q).2*cos φ
      rw [hb]
      cases b
      · change t/4 < (inset ψ t t+s)*sin φ - t*cos φ
        linarith [mul_nonneg hs hsi]
      · simpa [layer,ray_projection] using hg
    have hm : |(P.1-Q.1)*sin φ| ≤ t/20 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans hx
    have hn : |(P.2.1-Q.2.1)*cos φ| ≤ t/20 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans hy
    linarith [(abs_le.mp hm).1,(abs_le.mp hn).2]

#print axioms Initial.miter
#print axioms Initial.size
#print axioms opposite

end SaddleShell.DividerMotion
