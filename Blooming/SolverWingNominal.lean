import AcyclicRay

noncomputable section
namespace TriangleTree.Fan
open Finset
set_option maxHeartbeats 400000

variable (p : Fan) {m : ℕ}

theorem subspan {i : ℕ} (hi : i ≤ m) : p.span i ≤ p.span m :=
  sum_le_sum_of_subset_of_nonneg (range_mono hi) (fun k _ _ => p.pos k)

theorem span_nonneg (i) : 0 ≤ p.span i := sum_nonneg fun j _ => p.pos j

theorem ray_small (small : p.span m ≤ 1) {i : ℕ} (hi : i ≤ m) :
    1/2 ≤ p.along i ∧ |p.up i| ≤ p.span m := by
  have b := p.subspan hi
  have z := p.span_nonneg i
  have w := pow_le_pow_left₀ z (b.trans small) 2
  constructor
  · linarith only [abs_le.mp (p.along_bound i),w]
  · apply le_trans _ b
    apply le_of_sq_le_sq _ z
    rw [sq_abs]
    linarith only [p.distance_sq i,sq_nonneg (p.along i-1),sq_nonneg (p.side i)]

theorem flat_step (small : p.span m ≤ 1) (flat : ∀ j, p.side j = 0)
    {i : ℕ} (hi : i < m) : |p.along (i+1)-p.along i| ≤ 2*p.span m*p.chord i := by
  obtain ⟨l,u⟩ := p.ray_small small hi.le
  obtain ⟨r,v⟩ := p.ray_small small hi
  have a := p.unit i
  have b := p.unit (i+1)
  rw [flat] at a b
  have e : (p.along (i+1)-p.along i)*(p.along (i+1)+p.along i) =
      -((p.up (i+1)+p.up i)*(p.up (i+1)-p.up i)) := by linarith only [a,b]
  have lo : 1 ≤ |p.along (i+1)+p.along i| :=
    le_trans (by linarith) (le_abs_self _)
  refine (le_mul_of_one_le_right (abs_nonneg _) lo).trans ?_
  rw [← abs_mul,e,abs_neg,abs_mul]
  exact mul_le_mul ((abs_add_le _ _).trans (by linarith)) (p.up_bound i)
    (abs_nonneg _) (by have := p.span_nonneg m; positivity)

theorem nominal (small : p.span m ≤ 1) (flat : ∀ j, p.side j = 0)
    (order : ∀ i < m, p.up i ≤ p.up (i+1)) :
    p.loss m ≤ 4 * p.span m ^ 3 := by
  have step (i : ℕ) (hi : i < m) : p.cost i ≤ 4*p.span m^2*p.chord i := by
    have q := p.step i
    rw [flat,flat] at q
    have d := p.up_bound i
    have t := order i hi
    rcases (p.pos i).eq_or_lt with z|z
    · unfold cost
      rw [← z]
      linarith
    have h := pow_le_pow_left₀ (abs_nonneg _) (p.flat_step small flat hi) 2
    rw [sq_abs] at h
    apply le_of_mul_le_mul_left _ z
    have extra := mul_nonneg (sub_nonneg.mpr t) (p.positive i)
    unfold cost at *
    linarith only [extra,h,q]
  have d := sum_le_sum (s:=range m) fun i hi => step i (mem_range.mp hi)
  unfold loss
  refine d.trans ?_
  rw [← mul_sum]
  unfold span
  exact le_of_eq (by ring)

#print axioms nominal
end TriangleTree.Fan
