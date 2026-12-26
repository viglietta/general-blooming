import DividerSolve

noncomputable section
namespace TriangleTree
open Finset

theorem sphere_degree (v e f : ℕ) (euler : v + f = e + 2)
    (tri : 3*f = 2*e) :
    (2*e ≤ 4*v → f ≤ 8) ∧ (2*e ≤ 5*v → f ≤ 20) ∧
    (20 < f → 5*v < 2*e) := by omega

structure Fan where
  along : ℕ → ℝ
  up : ℕ → ℝ
  side : ℕ → ℝ
  chord : ℕ → ℝ
  start : along 0 = 1 ∧ up 0 = 0 ∧ side 0 = 0
  unit : ∀ i, along i ^ 2 + up i ^ 2 + side i ^ 2 = 1
  pos : ∀ i, 0 ≤ chord i
  step : ∀ i, (along (i+1)-along i)^2 + (up (i+1)-up i)^2 +
    (side (i+1)-side i)^2 = chord i ^ 2

namespace Fan
variable (p : Fan)
def span (j : ℕ) := ∑ i ∈ range j, p.chord i
def cost (i : ℕ) := p.chord i - (p.up (i+1) - p.up i)
def loss (j : ℕ) := ∑ i ∈ range j, p.cost i

theorem up_bound (i : ℕ) : |p.up (i+1) - p.up i| ≤ p.chord i := by
  apply le_of_sq_le_sq _ (p.pos i)
  rw [sq_abs]
  nlinarith only [p.step i, sq_nonneg (p.along (i+1)-p.along i),
    sq_nonneg (p.side (i+1)-p.side i)]

theorem positive (i : ℕ) : 0 ≤ p.cost i :=
  sub_nonneg.mpr (le_trans (le_abs_self _) (p.up_bound i))

theorem loss_nonneg (i : ℕ) : 0 ≤ p.loss i :=
  sum_nonneg (fun j _ => p.positive j)

theorem mono {i j : ℕ} (h : i ≤ j) : p.loss i ≤ p.loss j :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) (fun k _ _ => p.positive k)

theorem formula (i : ℕ) : p.loss i = p.span i - p.up i := by
  unfold loss cost span
  rw [sum_sub_distrib,sum_range_sub,p.start.2.1,sub_zero]

theorem side_cost (i : ℕ) :
    (p.side (i+1)-p.side i)^2 ≤ p.chord i * (2 * p.cost i) := by
  unfold cost
  nlinarith only [p.step i,sq_nonneg (p.along (i+1)-p.along i),
    sq_nonneg (p.chord i - (p.up (i+1)-p.up i))]

theorem side_sq (j : ℕ) : p.side j ^ 2 ≤ p.span j * (2 * p.loss j) := by
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul (range j)
    (fun i _ => p.pos i) (fun i _ => mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (p.positive i))
    (fun i _ => p.side_cost i)
  simpa only [sum_range_sub,p.start.2.2,sub_zero,← mul_sum,span,loss] using h

theorem distance_sq (j : ℕ) :
    (p.along j - 1)^2 + p.up j ^ 2 + p.side j ^ 2 ≤ p.span j ^ 2 := by
  induction j with
  | zero => simp [span,p.start.1,p.start.2.1,p.start.2.2]
  | succ j ih =>
    have triangle (a b c u v w d e : ℝ)
        (hd : 0 ≤ d) (he : 0 ≤ e)
        (x : a^2+b^2+c^2 ≤ d^2) (y : u^2+v^2+w^2 = e^2) :
        (a+u)^2+(b+v)^2+(c+w)^2 ≤ (d+e)^2 := by
      have cs : (a*u+b*v+c*w)^2 ≤ (d*e)^2 := by
        rw [mul_pow]
        have aux := mul_le_mul_of_nonneg_right x (sq_nonneg e)
        rw [← y] at aux
        rw [← y]
        linarith only [aux,sq_nonneg (a*v-b*u),sq_nonneg (a*w-c*u),sq_nonneg (b*w-c*v)]
      have z := le_of_sq_le_sq cs (mul_nonneg hd he)
      linarith
    have a := triangle _ _ _ _ _ _ _ _
      (show 0 ≤ p.span j from sum_nonneg (fun i _ => p.pos i)) (p.pos j) ih (p.step j)
    rw [show p.span (j+1) = p.span j + p.chord j by simp only [span,sum_range_succ]]
    convert a using 1
    ring

theorem along_bound (j : ℕ) : |1 - p.along j| ≤ p.span j ^ 2 / 2 := by
  have h := p.unit j
  have eq : 2*(1 - p.along j) =
      (p.along j - 1)^2 + p.up j ^ 2 + p.side j ^ 2 := by linarith
  apply abs_le.mpr
  constructor
  · nlinarith only [eq,sq_nonneg (p.span j),sq_nonneg (p.along j - 1),
      sq_nonneg (p.up j),sq_nonneg (p.side j)]
  · linarith only [eq,p.distance_sq j]

theorem compare (q : Fan) (lengths : p.chord = q.chord) (flat : ∀ j, q.side j = 0)
    {m j : ℕ} (hj : j ≤ m) :
    p.up j - q.up j = q.loss j - p.loss j ∧
    (p.side j - q.side j)^2 ≤ 2*p.span m*p.loss m ∧
    |p.along j-q.along j| ≤ p.span m ^ 2 := by
  have step : p.span j ≤ p.span m :=
    sum_le_sum_of_subset_of_nonneg (range_mono hj) (fun k _ _ => p.pos k)
  have nn : 0 ≤ p.span j := sum_nonneg (fun i _ => p.pos i)
  have h : q.span j = p.span j := by rw [span,span,lengths]
  refine ⟨by rw [formula,formula,h]; ring,?_,?_⟩
  · rw [flat,sub_zero]
    apply le_trans (p.side_sq j)
    rw [show 2*p.span m*p.loss m = p.span m*(2*p.loss m) by ring]
    exact mul_le_mul step (by linarith [p.mono hj]) (by linarith [p.loss_nonneg j]) (nn.trans step)
  · have l := p.along_bound j
    have r := q.along_bound j
    rw [h] at r
    have sq := pow_le_pow_left₀ nn step 2
    apply abs_le.mpr
    constructor <;> linarith only [sq,abs_le.mp l,abs_le.mp r]

#print axioms compare
end Fan
end TriangleTree
