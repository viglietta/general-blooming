import SolverGridSpan
import SolverGridMono

namespace Bridge.Workspace.Grid
open FiniteDrawing.FiniteZero Finset Rewrite

variable {ι : Type} {k : ℕ} (v : (ι → ℝ) → ℕ → ℝ)
    (slot : ι → ℕ) (lt : ∀ i, slot i < k) (ok : ∀ x i, v x (slot i) = x i)
    (cover : ∀ j < k, ∃ i, slot i = j)

noncomputable def point (D u : ℕ) (i : ι) : ℝ := digits D u (slot i)

include lt ok cover in
theorem interpolation {D : ℕ} {f : (ι → ℝ) → ℝ} (hf : Degree D f)
    (w : ℕ → ℕ → ℤ) (hw : Moments D w) (z : ι → ℝ) :
    interpolate k D w (v z) (fun u => f (point slot D u)) =
      (scale D w : ℝ)^k * f z := by
  let P (a : (ι → ℝ) → ℝ) := interpolate k D w (v z) (fun u => a (point slot D u)) =
    (scale D w : ℝ)^k * a z
  have plus (a b) (ha : P a) (hb : P b) : P (fun x => a x + b x) := by
    unfold P interpolate at *
    simp only [add_mul,sum_add_distrib,mul_add,ha,hb]
  have smul (a) (r : ℝ) (ha : P a) : P (fun x => a x * r) := by
    unfold P interpolate at *
    rw [← mul_assoc,← ha,sum_mul]
    apply sum_congr rfl
    intro i _
    simp only [sum_mul]
    apply sum_congr rfl
    intro u _
    ring
  have mon (p) (h : weight k p ≤ D) :
      P (fun x => 1 * ∏ j ∈ range k, v x j ^ p j) := by
    have e (u) : (∏ j ∈ range k, v (point slot D u) j ^ p j) =
        ∏ j ∈ range k, (digits D u j : ℝ) ^ p j := by
      apply prod_congr rfl
      intro j hj
      obtain ⟨i,rfl⟩ := cover j (mem_range.mp hj)
      rw [ok]
      rfl
    unfold P
    simp only [one_mul,e]
    exact interpolate_mono k D w hw (v z) p h
  simpa only [one_mul] using linear_test v slot lt ok P plus smul hf (fun _ => 1) mon

#print axioms interpolation
end Bridge.Workspace.Grid
