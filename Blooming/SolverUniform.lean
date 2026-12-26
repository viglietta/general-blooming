import SolverCoercive
import SolverRootBound

namespace FiniteDrawing.FiniteZero
open Filter Topology Slope
variable {ι : Type} [Fintype ι] {d : ℕ} {F : (ι → ℝ) → ℝ}

def stationary (d : ℕ) (F : (ι → ℝ) → ℝ) :=
  {p : ℝ × (ι → ℝ) | 0 < p.1 ∧ ∀ᶠ z in 𝓝 p.2,
    F p.2 + p.1 * penalty d p.2 ≤ F z + p.1 * penalty d z}

theorem critical_axis {ε : ℝ} {x : ι → ℝ} (hx : (ε,x) ∈ stationary d F)
    (i : ι) {q : ℝ → ℝ} (cq : Continuous q)
    (eq : ∀ t, F (axis i x t) = F x + t * q t) :
    ε * (x i)^(2*d+1) = -(((2*d+2 : ℕ) : ℝ)⁻¹) * q 0 := by
  replace hx := hx.2
  let c := ((2*d+2 : ℕ) : ℝ)
  have hc : 0 < c := Nat.cast_pos.mpr (by omega)
  change ∀ᶠ z in 𝓝 x, F x + ε * (∑ j, x j ^ (2*d+2)) ≤
    F z + ε * (∑ j, z j ^ (2*d+2)) at hx
  have ca : Tendsto (axis i x) (𝓝 0) (𝓝 x) := by
    have a := (axis_continuous i x).tendsto 0
    rwa [axis_zero] at a
  have e : q 0 + ε * power (x i) (2*d+2) 0 = 0 := by
    apply minimum (cq.add (continuous_const.mul (power_continuous (x i) (2*d+2))))
    filter_upwards [ca.eventually hx] with t ht
    rw [eq,sum_eq] at ht
    change 0 ≤ t * (q t + ε * power (x i) (2*d+2) t)
    linarith only [ht]
  rw [power_zero] at e
  change q 0 + ε * (c * x i ^ (2*d+1)) = 0 at e
  change ε * x i ^ (2*d+1) = -(c⁻¹) * q 0
  apply mul_left_cancel₀ hc.ne'
  rw [← mul_assoc c (-(c⁻¹)),mul_neg,mul_inv_cancel₀ hc.ne',neg_mul,one_mul]
  linarith only [e]

theorem uniform_critical (h : Degree d F) :
    ∃ f : ι → (ι → ℝ) → ℝ, (∀ i, Degree d (f i)) ∧
      ∀ p ∈ stationary d F, ∀ i, p.1 * (p.2 i)^(2*d+1) = f i p.2 := by
  choose q dq cq eq using divided h
  refine ⟨fun i x => -(((2*d+2 : ℕ) : ℝ)⁻¹) * q i x 0,fun i => ?_,?_⟩
  · exact ((Degree.const _).mul (dq i)).raise (by omega)
  exact fun p hp i => critical_axis hp i (cq i p.2) (eq i p.2)

theorem uniform_bound {D : ℕ} {f : ι → (ι → ℝ) → ℝ} (hf : ∀ i, Degree D (f i))
    {ε : ℝ} (he : 0 < ε) {A : Type} [Fintype A] (x : A → ι → ℝ)
    (inj : Function.Injective x) (eq : ∀ a i, ε * (x a i)^(D+1) = f i (x a)) :
    Fintype.card A ≤ (D+1)^Fintype.card ι := by
  apply root_bound D (fun i z => ε⁻¹ * f i z)
    (fun i => ((Degree.const _).mul (hf i)).raise (by omega)) x inj
  intro a i
  rw [← eq,inv_mul_cancel_left₀ he.ne']

#print axioms uniform_critical
#print axioms uniform_bound
end FiniteDrawing.FiniteZero
