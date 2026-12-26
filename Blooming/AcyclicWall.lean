import AcyclicRay

noncomputable section
namespace TriangleTree
open SaddleMount.DividerSolve

def wall (t : ℝ) := (4-t)/4 - 1/64

theorem wall_minorant (t : ℝ) (h : t ≤ 4+1/32) :
    |t-4| / 4 - 1/32 ≤ wall t := by
  unfold wall
  rcases le_total t 4 with a|a
  · rw [abs_of_nonpos (by linarith : t-4 ≤ 0)]
    linarith
  · rw [abs_of_nonneg (by linarith : 0 ≤ t-4)]
    linarith

theorem wall_margin : wall 4 = -1/64 := by norm_num [wall]

theorem ceiling (t : ℝ) (h : -4 ≤ t) : wall t < 3 := by
  unfold wall
  linarith

def weight (t : ℝ) := (t+4+1/32) / (8+2/32)

theorem weight_bounds (t : ℝ) (ht : |t| ≤ 4) :
    1/258 ≤ weight t ∧ weight t ≤ 1-1/258 := by
  rw [show weight t = (32*t+129)/258 by unfold weight; ring]
  constructor <;> linarith only [abs_le.mp ht]

def gain (t u e f : ℝ) := u * ((1-weight t)*e + weight t*f)

theorem gain_nonneg {t u e f : ℝ} (ht : |t| ≤ 4)
    (hu : 1 ≤ u) (he : 0 ≤ e) (hf : 0 ≤ f) :
    0 ≤ gain t u e f := by
  have h := weight_bounds t ht
  exact mul_nonneg (by linarith) (add_nonneg (mul_nonneg (by linarith) he)
    (mul_nonneg (by linarith) hf))

theorem gain_large {t u e : ℝ} (ht : |t| ≤ 4) (hu : 1 ≤ u)
    (he : 0 ≤ e) : 38 < gain t u e 10000 := by
  have h := weight_bounds t ht
  have a := mul_nonneg (show 0 ≤ 1-weight t by linarith) he
  have b : 38 < (1-weight t)*e + weight t * 10000 := by linarith
  unfold gain
  exact b.trans_le (le_mul_of_one_le_left (by linarith) hu)

theorem terminal {t u e other h₁ h₂ l₁ l₂ : ℝ} (ht : |t| ≤ 4) (hu : 1 ≤ u)
    (he : 0 ≤ e) (ho : 0 ≤ other) (c₁ : l₁ ≤ 3) (c₂ : l₂ ≤ 3)
    (f₁ : |h₁-(gain t u e 10000 - 5)| ≤ 1)
    (f₂ : |h₂-(other + 5)| ≤ 1) :
    l₁ < h₁ ∧ l₂ < h₂ := by
  have h := gain_large ht hu he
  constructor <;> linarith only [abs_le.mp f₁,abs_le.mp f₂,h,ho,c₁,c₂]

theorem ordinary {F G a b c d : ℝ} (hf : 0 ≤ F) (hg : 0 ≤ G)
    (ha : |a-F| ≤ 1/128) (hb : |b-G| ≤ 1/128)
    (hc : c ≤ -1/64) (hd : d ≤ -1/64) :
    c < a ∧ d < b := by
  constructor <;> linarith only [hf,hg,abs_le.mp ha,abs_le.mp hb,hc,hd]

theorem terminal_solve {t u e other l₁ l₂ : ℝ} (ht : |t| ≤ 4) (hu : 1 ≤ u)
    (he : 0 ≤ e) (ho : 0 ≤ other) (c₁ : l₁ ≤ 3) (c₂ : l₂ ≤ 3)
    (F : Vec →ᵃ[ℝ] Vec) (close : Near F (1/20))
    (pass : Vec → Prop) (h₁ h₂ : Vec → ℝ)
    (estimate : ∀ x, F x = 0 → (∀ i, |x i| ≤ 1/12) →
      pass x ∧ |h₁ x - (gain t u e 10000 - 5)| ≤ 1 ∧ |h₂ x - (other + 5)| ≤ 1) :
    ∃ x, F x = 0 ∧ pass x ∧ l₁ < h₁ x ∧ l₂ < h₂ x := by
  obtain ⟨x,hx,_,b⟩ := close.interior_zero le_rfl
  obtain ⟨p,q,w⟩ := estimate x hx (fun i => (b i).2.1)
  exact ⟨x,hx,p,terminal ht hu he ho c₁ c₂ q w⟩

#print axioms terminal_solve
#print axioms ordinary
end TriangleTree
