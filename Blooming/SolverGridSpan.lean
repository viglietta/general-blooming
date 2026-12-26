import SolverGridDefs

namespace Bridge.Workspace.Grid
open FiniteDrawing.FiniteZero Finset Rewrite

variable {ι : Type} {k : ℕ} (v : (ι → ℝ) → ℕ → ℝ)
    (slot : ι → ℕ) (lt : ∀ i, slot i < k) (ok : ∀ x i, v x (slot i) = x i)
    (P : ((ι → ℝ) → ℝ) → Prop)
    (add : ∀ f g, P f → P g → P (fun x => f x + g x))
    (scaleP : ∀ f (a : ℝ), P f → P (fun x => f x * a))

include lt ok add scaleP in
theorem linear_test {D : ℕ} {f : (ι → ℝ) → ℝ} (hf : Degree D f) (w : (ι → ℝ) → ℝ)
    (mon : ∀ p, weight k p ≤ D →
      P (fun x => w x * ∏ j ∈ range k, v x j ^ p j)) :
    P (fun x => w x * f x) := by
  induction hf generalizing w with
  | const a =>
    apply scaleP
    simpa only [pow_zero,prod_const_one,mul_one] using mon (fun _ => 0) (by simp [weight])
  | coord i =>
    have a := mon (unit (slot i) 1) (by simp [weight,unit,lt i])
    have e (x) : (∏ j ∈ range k, v x j ^ unit (slot i) 1 j) = x i := by
      rw [prod_eq_single_of_mem (slot i) (mem_range.mpr (lt i))]
      · simp [unit,ok]
      · intro j _ ne
        simp [unit,ne]
    simpa only [e] using a
  | add _ _ a b =>
    simp only [mul_add]
    exact add _ _ (a w mon) (b w mon)
  | @mul n m f g _ _ a b =>
    simp only [← mul_assoc]
    apply b
    intro q hq
    have h := a (fun x => w x * ∏ j ∈ range k, v x j ^ q j) (by
      intro p hp
      have t := mon (fun j => q j + p j) (by
        unfold weight at *
        rw [sum_add_distrib]
        omega)
      simpa only [pow_add,prod_mul_distrib,mul_assoc] using t)
    simpa only [mul_right_comm] using h
  | raise _ h a =>
    exact a w (fun p hp => mon p (hp.trans h))

#print axioms linear_test
end Bridge.Workspace.Grid
