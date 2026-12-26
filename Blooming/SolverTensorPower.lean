import SolverTensorStep

namespace Bridge.Workspace.Polar
open Finset
noncomputable section
variable {k d B n u m : ℕ} {W : Cube} {A : ℤ} {x : ℕ → ℝ}

theorem distribute (hd : 0 < d) (size : cells k d B ≤ 2^m)
    (h : room k d B u (n+1)) (f : ℕ → ℝ) :
    (∑ v ∈ range (2^m), (links k d B W u v : ℝ) * f v) =
    ∑ i ∈ range k, ∑ j ∈ range d, (W i (coords d u i) j : ℝ) *
      f (nextCell k d B u i j) := by
  simp only [links,Int.cast_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  have a := (fits hd h i (mem_range.mp hj)).1.trans_le size
  rw [sum_eq_single_of_mem _ (mem_range.mpr a)]
  · rw [ite_eq_left rfl]
  · intro v _ ne
    rw [ite_eq_right ne.symm,Int.cast_zero,zero_mul]

theorem tensor_power (hd : 0 < d) (size : cells k d B ≤ 2^m)
    (ok : Matches k d A W x) (T : ℕ → ℝ) (hu : u < cells k d B) (h : room k d B u n) :
    (∑ a ∈ range (cells k d B), (Walk.pow m (links k d B W) n u a : ℝ) * val k d B T x a) =
      ((A : ℝ) * dot k T x)^n * val k d B T x u := by
  induction n generalizing u with
  | zero =>
    rw [sum_eq_single_of_mem _ (mem_range.mpr hu)]
    · simp [Walk.pow]
    · exact fun a _ hne => by simp [Walk.pow,hne.symm]
  | succ n ih =>
    have aux := Walk.propagate_step m (links k d B W) (cells k d B)
      (fun a => a) (val k d B T x) (fun a l => l.trans_le size) n u (hu.trans_le size)
    refine aux.trans ?_
    rw [distribute hd size h,pow_succ,mul_assoc]
    calc
      _ = ((A : ℝ) * dot k T x)^n * ∑ i ∈ range k,
          ((A : ℝ) * (T i * x i) * val k d B T x u) := by
        rw [mul_sum]
        refine sum_congr rfl fun i hi => ?_
        rw [← collapse hd h (mem_range.mp hi) ok T,mul_sum]
        refine sum_congr rfl fun j hj => ?_
        have a := fits hd h i (mem_range.mp hj)
        rw [ih a.1 a.2.1,mul_left_comm]
      _ = _ := by rw [← sum_mul,← mul_sum,dot]

#print axioms tensor_power
end
end Bridge.Workspace.Polar
