import SolverPolarDefs

namespace Bridge.Workspace.Polar
open Finset Rewrite
open FiniteDrawing.FiniteZero Thom
noncomputable section

open Slope Filter Topology

theorem dot_axis (k : ℕ) (T x : ℕ → ℝ) (i : ℕ) (hi : i < k) (t : ℝ) :
    dot k (axis i T t) x = dot k T x + t * x i := by
  have eq (j : ℕ) : axis i T t j * x j =
      T j * x j + if j = i then t * x i else 0 := by
    by_cases h : j = i <;> simp [axis,h,add_mul]
  simp only [dot,eq,sum_add_distrib]
  simp [hi]

theorem mono_axis (k : ℕ) (p : ℕ → ℕ) (T : ℕ → ℝ) (i : ℕ) (hi : i < k) :
    ∃ q : ℝ → ℝ, Continuous q ∧
      q 0 = (p i : ℝ) * ∏ j ∈ range k, T j ^ (p j - (if j = i then 1 else 0)) ∧
      ∀ t, (∏ j ∈ range k, axis i T t j ^ p j) =
        (∏ j ∈ range k, T j ^ p j) + t * q t := by
  let m := ∏ j ∈ (range k).erase i, T j ^ p j
  refine ⟨fun t => power (T i) (p i) t * m,
    (power_continuous _ _).mul continuous_const,?_,?_⟩
  · have rest : (∏ j ∈ (range k).erase i, T j ^ (p j - (if j = i then 1 else 0))) = m := by
      apply prod_congr rfl
      intro j hj
      simp [ne_of_mem_erase hj]
    rw [← mul_prod_erase _ _ (mem_range.mpr hi),rest]
    cases p i with
    | zero => simp [power]
    | succ n => simp only [power_zero,ite_true,Nat.add_sub_cancel,mul_assoc]
  · intro t
    have rest : (∏ j ∈ (range k).erase i, axis i T t j ^ p j) = m := by
      apply prod_congr rfl
      intro j hj
      simp [axis,ne_of_mem_erase hj]
    rw [← mul_prod_erase _ _ (mem_range.mpr hi),rest,
      ← mul_prod_erase (range k) (fun j => T j ^ p j) (mem_range.mpr hi)]
    simp only [axis,ite_true]
    change (T i + t) ^ p i * m = T i ^ p i * m + t * (power (T i) (p i) t * m)
    rw [power_eq,add_mul,mul_assoc]

theorem row_axis (k M : ℕ) (c : Table) (T : ℕ → ℝ) (i : ℕ) (hi : i < k) (b : ℕ) :
    ∃ q : ℝ → ℝ, Continuous q ∧ q 0 = partialRow k M c T i b ∧
      ∀ t, row k M c (axis i T t) b = row k M c T b + t * q t := by
  choose q cont eq step using fun u => mono_axis k (digits M u) T i hi
  refine ⟨fun t => ∑ u ∈ range ((M+1)^k), (c u b : ℝ) * q u t,
    continuous_finsetSum _ fun u _ => continuous_const.mul (cont u),?_,?_⟩
  · simp only [eq,partialRow,mul_assoc]
  · intro t
    unfold row
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro u _
    rw [step u]
    ring

theorem parameter_axis (k M N : ℕ) (c : Table) (r : ℕ) (T : ℕ → ℝ) (i : ℕ)
    (hi : i < k) (y z : ℝ) :
    ∃ q : ℝ → ℝ, Continuous q ∧ q 0 = dH k M N c r T i y ∧
      ∀ t, H k M N c r (axis i T t) (y+t*z) =
        H k M N c r T (y+t*z) + t * q t := by
  choose q cont eq step using row_axis k M c T i hi
  refine ⟨fun t => ∑ b ∈ range (N-r+1), (q (b+r) t *
    (∏ a ∈ range r, ((b+a+1 : ℕ) : ℝ))) * (y+t*z)^b,?_,?_,?_⟩
  · exact continuous_finsetSum _ fun b _ => ((cont _).mul continuous_const).mul
      ((continuous_const.add (continuous_id.mul continuous_const)).pow _)
  · simp only [eq,dH,jet,Thom.value,iterate_diff,zero_mul,add_zero]
  · intro t
    unfold H jet Thom.value
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro b _
    rw [iterate_diff,iterate_diff,step]
    ring

theorem measured_axis (k M N : ℕ) (c : Table) (r : ℕ) (hr : r < N) (T : ℕ → ℝ) (y : ℝ) :
    ∃ q : ℝ → ℝ, Continuous q ∧ q 0 = H k M N c (r+1) T y ∧
      ∀ t, H k M N c r T (y+t) = H k M N c r T y + t * q t := by
  have h := value_slope (N-(r+1)) (diff^[r] (row k M c T)) y
  rw [show N - (r+1) + 1 = N-r by omega] at h
  unfold H jet
  rw [Function.iterate_succ_apply']
  exact h

theorem coordinate (k M N : ℕ) (c : Table) (r : ℕ) (hr : r < N) (x : ℕ → ℝ)
    (h : ∀ S, H k M N c r S (dot k S x) = 0)
    (T : ℕ → ℝ) (ne : H k M N c (r+1) T (dot k T x) ≠ 0) (i : ℕ) (hi : i < k) :
    x i = -(dH k M N c r T i (dot k T x)) / H k M N c (r+1) T (dot k T x) := by
  obtain ⟨p,hp,ep,dp⟩ := parameter_axis k M N c r T i hi (dot k T x) (x i)
  obtain ⟨q,hq,eq,dq⟩ := measured_axis k M N c r hr T (dot k T x)
  let f := fun t => x i * q (t * x i) + p t
  have cf : Continuous f := (continuous_const.mul
    (hq.comp (continuous_id.mul continuous_const))).add hp
  have z : f 0 = 0 := by
    apply minimum cf
    apply Filter.Eventually.of_forall
    intro t
    have a := h (axis i T t)
    rw [dot_axis k T x i hi,dp,dq,h T,zero_add] at a
    unfold f
    rw [mul_add,← mul_assoc,a]
  simp only [f,zero_mul,eq,ep] at z
  exact (eq_div_iff ne).mpr (eq_neg_of_add_eq_zero_left z)

#print axioms coordinate

end
end Bridge.Workspace.Polar
