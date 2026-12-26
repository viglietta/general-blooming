import SolverDegree

namespace FiniteDrawing.FiniteZero
open Filter Topology
open scoped Classical

namespace Slope
variable {ι : Type} {d : ℕ} {F : (ι → ℝ) → ℝ}

noncomputable def axis (i : ι) (x : ι → ℝ) (t : ℝ) (j : ι) :=
  if j = i then x j + t else x j

theorem axis_zero (i : ι) (x : ι → ℝ) : axis i x 0 = x := by
  funext j
  simp [axis]

theorem axis_continuous (i : ι) (x : ι → ℝ) : Continuous (axis i x) := by
  apply continuous_pi
  intro j
  by_cases h : j = i
  · simp only [axis,h,ite_true]
    exact continuous_const.add continuous_id
  · simp only [axis,ite_eq_right h]
    exact continuous_const

theorem divided (h : Degree d F) (i : ι) :
    ∃ q : (ι → ℝ) → ℝ → ℝ, Degree d (fun x => q x 0) ∧
      (∀ x, Continuous (q x)) ∧ ∀ x t, F (axis i x t) = F x + t * q x t := by
  induction h with
  | const a =>
    exact ⟨fun _ _ => 0,.const 0,fun _ => continuous_const,fun _ _ => by simp⟩
  | coord j =>
    refine ⟨fun _ _ => if j = i then 1 else 0,
      .raise (.const _) (Nat.zero_le _),fun _ => continuous_const,?_⟩
    intro x t
    by_cases e : j = i <;> simp [axis,e]
  | raise _ le ih =>
    obtain ⟨q,dq,cq,eq⟩ := ih
    exact ⟨q,dq.raise le,cq,eq⟩
  | add _ _ hf hg =>
    obtain ⟨p,dp,cp,ep⟩ := hf
    obtain ⟨q,dq,cq,eq⟩ := hg
    refine ⟨fun x t => p x t + q x t,dp.add dq,fun x => (cp x).add (cq x),?_⟩
    intro x t
    simp only [ep,eq]
    ring
  | @mul n m f g df dg hf hg =>
    obtain ⟨p,dp,cp,ep⟩ := hf
    obtain ⟨q,dq,cq,eq⟩ := hg
    refine ⟨fun x t => p x t * (g x + t * q x t) + f x * q x t,?_,?_,?_⟩
    · simp only [zero_mul,add_zero]
      exact (dp.mul dg).add (df.mul dq)
    · intro x
      exact ((cp x).mul (continuous_const.add (continuous_id.mul (cq x)))).add
        (continuous_const.mul (cq x))
    · intro x t
      simp only [ep,eq]
      ring

noncomputable def power (a : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n+1, t => power a n t * (a+t) + a^n

theorem power_eq (a : ℝ) (n : ℕ) (t : ℝ) :
    (a+t)^n = a^n + t * power a n t := by
  induction n with
  | zero => simp [power]
  | succ n ih =>
    rw [pow_succ,pow_succ,ih,power]
    ring

theorem power_zero (a : ℝ) (n : ℕ) : power a (n+1) 0 = ((n+1 : ℕ) : ℝ) * a^n := by
  induction n with
  | zero => simp [power]
  | succ n ih =>
    rw [power,ih,pow_succ]
    simp only [Nat.cast_add,Nat.cast_one]
    ring

theorem power_continuous (a : ℝ) (n : ℕ) : Continuous (power a n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    exact (ih.mul (continuous_const.add continuous_id)).add continuous_const

theorem sum_eq [Fintype ι] (i : ι) (x : ι → ℝ) (t : ℝ) (n : ℕ) :
    (∑ j, (axis i x t j)^n) = (∑ j, x j ^ n) + t * power (x i) n t := by
  have e (j : ι) : (axis i x t j)^n = x j ^ n + if j = i then t * power (x i) n t else 0 := by
    by_cases h : j = i
    · subst j
      simp only [axis,ite_true,power_eq]
    · simp [axis,h]
  simp only [e,Finset.sum_add_distrib]
  simp

theorem minimum {q : ℝ → ℝ} (hq : Continuous q)
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ t * q t) : q 0 = 0 := by
  apply le_antisymm
  · apply le_of_tendsto (hq.continuousAt.continuousWithinAt (s:=Set.Iio (0 : ℝ)))
    filter_upwards [h.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht lt
    exact le_of_not_gt (fun a => (mul_neg_of_neg_of_pos lt a).not_ge ht)
  · apply ge_of_tendsto (hq.continuousAt.continuousWithinAt (s:=Set.Ioi (0 : ℝ)))
    filter_upwards [h.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht lt
    exact le_of_not_gt (fun a => (mul_neg_of_pos_of_neg lt a).not_ge ht)

end Slope

open Slope
theorem critical {ι : Type} [Fintype ι] {d : ℕ} {F : (ι → ℝ) → ℝ}
    (h : Degree d F) {ε : ℝ} (he : 0 < ε) :
    ∃ f : ι → (ι → ℝ) → ℝ, (∀ i, Degree (2*d) (f i)) ∧ ∀ x : ι → ℝ,
      (∀ᶠ y in 𝓝 x, F x + ε * (∑ i, x i ^ (2*d+2)) ≤ F y + ε * (∑ i, y i ^ (2*d+2))) →
      ∀ i, x i ^ (2*d+1) = f i x := by
  choose q dq cq eq using divided h
  let c := ε * ((2*d+2 : ℕ) : ℝ)
  have hc : 0 < c := mul_pos he (Nat.cast_pos.mpr (by omega))
  refine ⟨fun i x => -(c⁻¹) * q i x 0,fun i => ?_,?_⟩
  · exact ((Degree.const _).mul (dq i)).raise (by omega)
  intro x hx i
  have ca : Tendsto (axis i x) (𝓝 0) (𝓝 x) := by
    have a := (axis_continuous i x).tendsto 0
    rwa [axis_zero] at a
  have e : q i x 0 + ε * power (x i) (2*d+2) 0 = 0 := by
    apply minimum ((cq i x).add (continuous_const.mul (power_continuous (x i) (2*d+2))))
    filter_upwards [ca.eventually hx] with t ht
    rw [eq,sum_eq] at ht
    change 0 ≤ t * (q i x t + ε * power (x i) (2*d+2) t)
    linarith only [ht]
  rw [power_zero,← mul_assoc] at e
  change q i x 0 + c * x i ^ (2*d+1) = 0 at e
  apply mul_left_cancel₀ hc.ne'
  rw [← mul_assoc,mul_neg,mul_inv_cancel₀ hc.ne',neg_mul,one_mul]
  exact eq_neg_of_add_eq_zero_left (by rwa [add_comm])

#print axioms critical
end FiniteDrawing.FiniteZero
