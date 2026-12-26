import SolverWingNominal

noncomputable section
namespace TriangleTree.Fan
open Finset
set_option maxHeartbeats 400000

variable (p q : Fan) {m i : ℕ} {T R : ℝ}

def energy (T : ℝ) (j : ℕ) := T * p.loss j

theorem energy_mono (ht : 0 ≤ T) (hi : i ≤ m) : p.energy T i ≤ p.energy T m :=
  mul_le_mul_of_nonneg_left (p.mono hi) ht

theorem energy_pos (ht : 0 ≤ T) (i : ℕ) : 0 ≤ p.energy T i :=
  mul_nonneg ht (p.loss_nonneg i)

structure Control (p q : Fan) (m : ℕ) : Prop where
  equal : p.chord = q.chord
  small : p.span m ≤ 1
  flat : ∀ j, q.side j = 0
  order : ∀ j < m, q.up j ≤ q.up (j+1)

variable {p q}

theorem Control.drift (c : Control p q m) (hi : i ≤ m) (hr : 0 ≤ R)
    (ht : 0 < T) (u : ℝ) :
    |R*(p.along i-q.along i)| ≤ R*p.span m^2 ∧
    (R*(p.side i-q.side i))^2 ≤ 2*(R/T)^2 * (T*p.span m) * p.energy T m ∧
    |R*(p.up i-q.up i) + u*p.energy T i| ≤
      4*R*p.span m^3 + |u-R/T| * p.energy T m := by
  obtain ⟨a,b,d⟩ := p.compare q c.equal c.flat hi
  have h : q.span m = p.span m := by rw [span,span,c.equal]
  have w := q.nominal (h.trans_le c.small) c.flat c.order
  rw [h] at w
  refine ⟨?_,?_,?_⟩
  · rw [abs_mul,abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left d hr
  · rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left b (sq_nonneg R)).trans_eq ?_
    rw [energy]
    field_simp
  · have e : R*(p.up i-q.up i) + u*p.energy T i =
        R*q.loss i + (u-R/T)*p.energy T i := by
      rw [a,energy]
      field_simp
      ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_of_nonneg (mul_nonneg hr (q.loss_nonneg i)),mul_comm 4 R,mul_assoc]
      exact mul_le_mul_of_nonneg_left ((q.mono hi).trans w) hr
    · rw [abs_mul,abs_of_nonneg (p.energy_pos ht.le i)]
      exact mul_le_mul_of_nonneg_left (p.energy_mono ht.le hi) (abs_nonneg _)

#print axioms Control.drift
end TriangleTree.Fan
